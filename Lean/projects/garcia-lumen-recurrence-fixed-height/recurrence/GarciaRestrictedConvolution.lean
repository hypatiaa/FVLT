import GarciaElementaryTail

namespace GarciaRecurrenceAdapter
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private def f : ArithmeticFunction ℝ :=
  ⟨restrictedMobius, by simp [restrictedMobius]⟩

private def e : ArithmeticFunction ℝ :=
  ⟨fun n => if 3 ∣ n then 0 else 1, by simp⟩

theorem restrictedMobius_convolution_indicator : f * e = 1 := by
  ext n
  by_cases h : 3 ∣ n
  · have hn : n ≠ 1 := by rintro rfl; norm_num at h
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne hn]
    apply sum_eq_zero
    intro ab hab
    have heq := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hd : 3 ∣ ab.1 * ab.2 := heq.symm ▸ h
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).1 hd with ha | hb
    · simp [f, e, restrictedMobius, ha]
    · simp [f, e, restrictedMobius, hb]
  · have hz := congrArg (fun g : ArithmeticFunction ℝ => g n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    rw [ArithmeticFunction.mul_apply] at hz ⊢
    rw [← hz]
    apply sum_congr rfl
    intro ab hab
    obtain ⟨hm, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    have ha : ¬ 3 ∣ ab.1 := by
      intro ha
      exact h (hm ▸ dvd_mul_of_dvd_left ha ab.2)
    have hb : ¬ 3 ∣ ab.2 := by
      intro hb
      exact h (hm ▸ dvd_mul_of_dvd_right hb ab.1)
    have hb0 : ab.2 ≠ 0 := by
      intro hz
      exact hn (by simpa [hz] using hm.symm)
    simp [f, e, restrictedMobius, ha, hb, ArithmeticFunction.zeta_apply_ne hb0]

private def trunc (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ D then f n else 0, by simp⟩

private def omitted (D : ℕ) : ArithmeticFunction ℝ := f - trunc D

private theorem omitted_zero {D n : ℕ} (h : n ≤ D) : omitted D n = 0 := by
  change f n - (if n ≤ D then f n else 0) = 0
  simp [h]

private theorem omitted_mul_zero {X n : ℕ} (hn : n ≤ X) :
    (omitted (Nat.sqrt X) * omitted (Nat.sqrt X)) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro ab hab
  have heq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases ha : ab.1 ≤ Nat.sqrt X
  · rw [omitted_zero ha, zero_mul]
  · have hb : ab.2 ≤ Nat.sqrt X := by
      by_contra! h
      have hmul := Nat.mul_le_mul (show Nat.sqrt X+1 ≤ ab.1 by omega)
        (show Nat.sqrt X+1 ≤ ab.2 by omega)
      rw [heq] at hmul
      have hlt : Nat.sqrt X+1 ≤ Nat.sqrt X := Nat.le_sqrt.2 (hmul.trans hn)
      omega
    rw [omitted_zero hb, mul_zero]

private theorem omitted_mul_e_zero {X n : ℕ} (hn : n ≤ X) :
    (omitted (Nat.sqrt X) * omitted (Nat.sqrt X) * e) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro ab hab
  obtain ⟨hm, hp⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  have hb : 1 ≤ ab.2 := by
    by_contra! h
    have h0 : ab.2 = 0 := by omega
    exact hp (by simpa [h0] using hm.symm)
  have ha : ab.1 ≤ X := by
    have h := Nat.mul_le_mul_left ab.1 hb
    simpa [hm] using h.trans (by simpa [hm] using hn : ab.1 * ab.2 ≤ X)
  rw [omitted_mul_zero ha, zero_mul]

private theorem truncated_square (D : ℕ) :
    trunc D * trunc D * e = trunc D + trunc D - f + omitted D * omitted D * e := by
  have hf : trunc D = f - omitted D := by unfold omitted; ring
  calc
    trunc D * trunc D * e = f * (f * e) - omitted D * (f * e) -
        omitted D * (f * e) + omitted D * omitted D * e := by
      rw [hf]
      ring
    _ = _ := by rw [restrictedMobius_convolution_indicator]; simp only [mul_one]; rw [hf]; ring

theorem truncated_convolution_at {X n : ℕ} (hn : n ≤ X) :
    (trunc (Nat.sqrt X) * trunc (Nat.sqrt X) * e) n =
      trunc (Nat.sqrt X) n + trunc (Nat.sqrt X) n - f n := by
  rw [truncated_square]
  change trunc (Nat.sqrt X) n + trunc (Nat.sqrt X) n - f n +
      (omitted (Nat.sqrt X) * omitted (Nat.sqrt X) * e) n = _
  rw [omitted_mul_e_zero hn, add_zero]

private theorem convolution_prefix (u v : ArithmeticFunction ℝ) (X : ℕ) :
    (∑ n ∈ Icc 1 X, (u*v) n) =
      ∑ a ∈ Icc 1 X, u a * ∑ b ∈ Icc 1 (X/a), v b := by
  classical
  simp only [ArithmeticFunction.mul_apply, mul_sum]
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun i _ => ⟨i.2.1, i.2.2⟩)
  · intro i hi
    obtain ⟨hin, hiab⟩ := mem_sigma.mp hi
    obtain ⟨hn, hnX⟩ := mem_Icc.mp hin
    obtain ⟨hm, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hiab
    have ha : 1 ≤ i.2.1 := by
      by_contra! h
      have h0 : i.2.1 = 0 := by omega
      exact hn0 (by simpa [h0] using hm.symm)
    have hb : 1 ≤ i.2.2 := by
      by_contra! h
      have h0 : i.2.2 = 0 := by omega
      exact hn0 (by simpa [h0] using hm.symm)
    have haX : i.2.1 ≤ X := (by simpa [hm] using Nat.mul_le_mul_left i.2.1 hb :
      i.2.1 ≤ i.1).trans hnX
    apply mem_sigma.mpr
    refine ⟨mem_Icc.mpr ⟨ha, haX⟩, mem_Icc.mpr ⟨hb, ?_⟩⟩
    exact (Nat.le_div_iff_mul_le ha).2 (by rwa [mul_comm, hm])
  · rintro ⟨n, a, b⟩ hi ⟨m, c, d⟩ hj h
    have ha : a = c := congrArg Sigma.fst h
    subst c
    have hb : b = d := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) h
    subst d
    have hn := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hi).2).1
    have hm := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hj).2).1
    change a*b = n at hn
    change a*b = m at hm
    exact congrArg (fun k : ℕ => (⟨k, (a,b)⟩ : Σ _ : ℕ, ℕ × ℕ)) (hn.symm.trans hm)
  · rintro ⟨a,b⟩ hi
    obtain ⟨ha, hb⟩ := mem_sigma.mp hi
    have ha0 : 1 ≤ a := (mem_Icc.mp ha).1
    have hb0 : 1 ≤ b := (mem_Icc.mp hb).1
    have hm : a*b ≤ X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le ha0).1 (mem_Icc.mp hb).2
    have hpos := Nat.mul_pos ha0 hb0
    exact ⟨⟨a*b, (a,b)⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos, hm⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩, rfl⟩
  · intro i hi
    rfl

#print axioms restrictedMobius_convolution_indicator
#print axioms truncated_convolution_at
#print axioms convolution_prefix

private theorem indicator_prefix (n : ℕ) :
    (∑ i ∈ Icc 1 n, e i) = (n : ℝ) - ((n/3 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), ih]
    change (n : ℝ) - ((n/3 : ℕ) : ℝ) + (if 3 ∣ n+1 then 0 else 1) =
      ((n+1 : ℕ) : ℝ) - (((n+1)/3 : ℕ) : ℝ)
    by_cases h : 3 ∣ n+1
    · have hq : (n+1)/3 = n/3+1 := by omega
      simp only [h, if_true, hq, Nat.cast_add, Nat.cast_one]
      ring
    · have hq : (n+1)/3 = n/3 := by omega
      simp only [h, if_false, hq, Nat.cast_add, Nat.cast_one]
      ring

private theorem sum_trunc_eq (D N : ℕ) (hDN : D ≤ N) (g : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, trunc D n * g n) = ∑ n ∈ Icc 1 D, f n * g n := by
  calc
    _ = ∑ n ∈ Icc 1 D, trunc D n * g n := by
      symm
      apply sum_subset
      · intro n hn
        exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans hDN⟩
      · intro n hn hnD
        have h : ¬ n ≤ D := fun h => hnD (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, h⟩)
        change (if n ≤ D then f n else 0) * g n = 0
        simp [h]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      change (if n ≤ D then f n else 0) * g n = _
      simp [(mem_Icc.mp hn).2]

private def floors (X m : ℕ) : ℝ := ((X / m : ℕ) : ℝ) - ((X / (3*m) : ℕ) : ℝ)

private theorem product_prefix (X : ℕ) :
    (∑ n ∈ Icc 1 X, (trunc (Nat.sqrt X) * trunc (Nat.sqrt X) * e) n) =
      ∑ ab ∈ pairs X, restrictedMobius ab.1 * restrictedMobius ab.2 * floors X (ab.1*ab.2) := by
  let D := Nat.sqrt X
  have hDX : D ≤ X := Nat.sqrt_le_self X
  simp only [mul_assoc]
  rw [convolution_prefix, sum_trunc_eq _ _ hDX, pairs, sum_product]
  apply sum_congr rfl
  intro a ha
  have ha0 : 0 < a := (mem_Icc.mp ha).1
  have haD : a ≤ D := (mem_Icc.mp ha).2
  have hdiv : D ≤ X/a := (Nat.le_div_iff_mul_le ha0).2
    ((Nat.mul_le_mul_left D haD).trans (sqrt_square_le X))
  rw [convolution_prefix, sum_trunc_eq _ _ hdiv, mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [indicator_prefix, Nat.div_div_eq_div_mul, ← SignedProductQuotients.third_quotient]
  dsimp [floors, f]

private theorem sum_trunc_plain (X : ℕ) :
    (∑ n ∈ Icc 1 X, trunc (Nat.sqrt X) n) = V (Nat.sqrt X) := by
  simpa [V, mobiusPrefix, f] using
    (sum_trunc_eq (Nat.sqrt X) X (Nat.sqrt_le_self X) (fun _ => 1))

theorem smallFactor_floor_sum (X : ℕ) :
    (∑ ab ∈ pairs X, restrictedMobius ab.1 * restrictedMobius ab.2 * floors X (ab.1*ab.2)) =
      2 * V (Nat.sqrt X) - V X := by
  rw [← product_prefix]
  calc
    _ = ∑ n ∈ Icc 1 X, (trunc (Nat.sqrt X) n + trunc (Nat.sqrt X) n - f n) := by
      apply sum_congr rfl
      intro n hn
      exact truncated_convolution_at (mem_Icc.mp hn).2
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_trunc_plain]
      change V (Nat.sqrt X) + V (Nat.sqrt X) - V X = _
      ring

private theorem region_sum (X : ℕ) :
    lowCorrection restrictedMobius X + (smallCorrection restrictedMobius X +
      highCorrection restrictedMobius X) =
      ∑ ab ∈ pairs X, restrictedMobius ab.1 * restrictedMobius ab.2 * kernel X (ab.1*ab.2) := by
  simp only [lowCorrection, smallCorrection, highCorrection, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro ab hab
  by_cases h : ab.1*ab.2 ≤ Nat.sqrt X
  · simp [h, not_lt_of_ge h]
  · by_cases k : cutoff X ≤ X/(ab.1*ab.2)
    · simp [h, lt_of_not_ge h, k, not_lt_of_ge k]
    · simp [h, lt_of_not_ge h, k, lt_of_not_ge k]

private theorem main_sum (X : ℕ) :
    (∑ ab ∈ pairs X, restrictedMobius ab.1 * restrictedMobius ab.2 *
      (2 * (X : ℝ) / (3 * ((ab.1 * ab.2 : ℕ) : ℝ)))) = mainTerm restrictedMobius X := by
  calc
    _ = ∑ ab ∈ pairs X, (2 * (X : ℝ) / 3) *
        ((restrictedMobius ab.1 / ab.1) * (restrictedMobius ab.2 / ab.2)) := by
      apply sum_congr rfl
      intro ab hab
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      have ha0 : (ab.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp ha).1)
      have hb0 : (ab.2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hb).1)
      push_cast
      field_simp [ha0, hb0]
    _ = _ := by
      unfold pairs mainTerm
      rw [← mul_sum, sum_product, pow_two, sum_mul]
      simp only [mul_sum]

theorem smallFactorIdentity_proved : SmallFactorIdentity := by
  intro X hX
  have h := smallFactor_floor_sum X
  have hsplit :
      (∑ ab ∈ pairs X, restrictedMobius ab.1 * restrictedMobius ab.2 * floors X (ab.1*ab.2)) =
        joint X + tail X := by
    unfold joint tail
    rw [add_assoc, region_sum, ← main_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro ab hab
    simp only [floors, SignedProductQuotients.centeredFloor, Nat.cast_mul]
    ring
  linarith

theorem garcia_from_joint (hJoint : JointSignedEstimate) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ X : ℕ, 0 < X →
      |V X| ≤ M * (X : ℝ)^((1/2 : ℝ) + ε) :=
  garcia_from_identity_joint smallFactorIdentity_proved hJoint

#print axioms smallFactorIdentity_proved
#print axioms garcia_from_joint

end
end GarciaRecurrenceAdapter
