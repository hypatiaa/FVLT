import GarciaRecurrenceAdapter

namespace GarciaRecurrenceAdapter
open Finset

private theorem cutoff_pos_le {X : ℕ} (hX : 0 < X) :
    0 < cutoff X ∧ cutoff X ≤ Nat.sqrt X := by
  have hd : 1 ≤ Nat.sqrt X := Nat.le_sqrt.2 (by omega)
  unfold cutoff
  omega

private theorem div_cutoff_bounds {X : ℕ} (hX : 0 < X) :
    Nat.sqrt X ≤ X / cutoff X ∧ X / cutoff X ≤ 8 * Nat.sqrt X := by
  let d := Nat.sqrt X
  obtain ⟨hq, hqd⟩ := cutoff_pos_le hX
  have hd : 1 ≤ d := Nat.le_sqrt.2 (by omega)
  have hdq : d ≤ 2 * cutoff X := by
    dsimp [cutoff, d]
    omega
  have hlower : d * d ≤ X := sqrt_square_le X
  have hupper : X < (d+1)*(d+1) := by
    by_contra! h
    have h' : d + 1 ≤ Nat.sqrt X := Nat.le_sqrt.2 h
    omega
  have h4 : (d+1)*(d+1) ≤ 4*d*d := by
    have hm := Nat.mul_le_mul (show d+1 ≤ 2*d by omega) (show d+1 ≤ 2*d by omega)
    nlinarith
  constructor
  · apply (Nat.le_div_iff_mul_le hq).2
    exact (Nat.mul_le_mul_left d hqd).trans hlower
  · apply Nat.div_le_of_le_mul
    have hm := Nat.mul_le_mul_left (4*d) hdq
    nlinarith

private def tailPairs (X : ℕ) : Finset (ℕ × ℕ) :=
  (pairs X).filter (fun ab => ab.1 * ab.2 ≤ X / cutoff X)

private theorem tail_eq_sum {X : ℕ} (hX : 0 < X) :
    tail X = ∑ ab ∈ tailPairs X,
      restrictedMobius ab.1 * restrictedMobius ab.2 * kernel X (ab.1 * ab.2) := by
  classical
  simp only [tail, smallCorrection, highCorrection, tailPairs, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro ab hab
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have hm : 0 < ab.1 * ab.2 :=
    Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  have hq := (cutoff_pos_le hX).1
  have hd := (div_cutoff_bounds hX).1
  have hiff := SignedProductQuotients.quotient_threshold_iff (X := X) hm hq
  by_cases hsmall : ab.1 * ab.2 ≤ Nat.sqrt X
  · simp [hsmall, not_lt_of_ge hsmall, hsmall.trans hd]
  · by_cases high : cutoff X ≤ X / (ab.1 * ab.2)
    · simp [hsmall, lt_of_not_ge hsmall, high, hiff.mp high]
    · simp [hsmall, high, mt hiff.mpr high]

private theorem harmonic_pairs (X : ℕ) (hX : 0 < X) :
    ((tailPairs X).card : ℝ) ≤ (X / cutoff X : ℕ) * (1 + Real.log (X / cutoff X : ℕ)) := by
  classical
  let d := Nat.sqrt X
  let t := X / cutoff X
  have hdt : d ≤ t := (div_cutoff_bounds hX).1
  have hcard : (tailPairs X).card =
      ∑ a ∈ Icc 1 d, ((Icc 1 d).filter (fun b => a*b ≤ t)).card := by
    simp_rw [Finset.card_eq_sum_ones, tailPairs, pairs, sum_filter, sum_product]
    rfl
  have hcast (a : ℕ) (ha : a ∈ Icc 1 d) :
      (((Icc 1 d).filter (fun b => a*b ≤ t)).card : ℝ) ≤ (t : ℝ) * (a : ℝ)⁻¹ := by
    have ha0 : 0 < a := (mem_Icc.mp ha).1
    have hsub : (Icc 1 d).filter (fun b => a*b ≤ t) ⊆ Icc 1 (t/a) := by
      intro b hb
      refine mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hb).1).1, ?_⟩
      rw [Nat.le_div_iff_mul_le ha0, mul_comm b a]
      exact (mem_filter.mp hb).2
    have hcount := card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcount
    have hcount' : (((Icc 1 d).filter (fun b => a*b ≤ t)).card : ℝ) ≤ (t/a : ℕ) := by
      exact_mod_cast hcount
    refine hcount'.trans ?_
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by exact_mod_cast ha0)).2
    exact_mod_cast Nat.div_mul_le_self t a
  calc
    ((tailPairs X).card : ℝ) ≤ ∑ a ∈ Icc 1 d, (t : ℝ) * (a : ℝ)⁻¹ := by
      rw [hcard, Nat.cast_sum]
      exact sum_le_sum hcast
    _ ≤ ∑ a ∈ Icc 1 t, (t : ℝ) * (a : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, (mem_Icc.mp ha).2.trans hdt⟩
      · intros
        positivity
    _ = (t : ℝ) * (harmonic t : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
    _ ≤ (t : ℝ) * (1 + Real.log t) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log t) (Nat.cast_nonneg _)

theorem restrictedMobius_abs_le_one (a : ℕ) : |restrictedMobius a| ≤ 1 := by
  unfold restrictedMobius
  split_ifs
  · norm_num
  · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))

theorem elementary_tail_32 (X : ℕ) (hX : 0 < X) :
    |tail X| ≤ 32 * (Nat.sqrt X : ℝ) * weight X := by
  let d := Nat.sqrt X
  let t := X / cutoff X
  have hd : 0 < d := (sqrt_scale hX).1
  have hdX : d ≤ X := (sqrt_scale hX).2.1
  have ht : 0 < t := hd.trans_le (div_cutoff_bounds hX).1
  have ht8 : (t : ℝ) ≤ 8 * (d : ℝ) := by exact_mod_cast (div_cutoff_bounds hX).2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogX : Real.log (X : ℝ) ≤ weight X * Real.log 2 :=
    (div_le_iff₀ logTwo_pos).1 (le_max_right _ _)
  have hw := one_le_weight X
  have hlogD : Real.log (d : ℝ) ≤ weight X := by
    calc
      _ ≤ Real.log (X : ℝ) := Real.log_le_log hdR (by exact_mod_cast hdX)
      _ ≤ weight X * Real.log 2 := hlogX
      _ ≤ weight X * 1 := mul_le_mul_of_nonneg_left hlog₂ (by linarith)
      _ = _ := mul_one _
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ)^3 by norm_num, Real.log_pow]
    norm_num
  have htlog := Real.log_le_log (show (0 : ℝ) < t by exact_mod_cast ht) ht8
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hdR.ne', hlog8] at htlog
  have hlogs : 1 + Real.log (t : ℝ) ≤ 6 * weight X := by linarith
  rw [tail_eq_sum hX]
  calc
    |∑ ab ∈ tailPairs X, restrictedMobius ab.1 * restrictedMobius ab.2 * kernel X (ab.1*ab.2)|
        ≤ ∑ ab ∈ tailPairs X,
          |restrictedMobius ab.1 * restrictedMobius ab.2 * kernel X (ab.1*ab.2)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ab ∈ tailPairs X, (2 / 3 : ℝ) := by
      apply sum_le_sum
      intro ab hab
      obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hab).1
      have hm : 0 < ab.1*ab.2 := Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
      obtain ⟨hl, hu⟩ := SignedProductQuotients.centeredFloor_bounds (X := X) hm
      have hker : |kernel X (ab.1*ab.2)| ≤ 2/3 := abs_le.mpr ⟨hl.le, hu⟩
      rw [abs_mul, abs_mul]
      calc
        |restrictedMobius ab.1| * |restrictedMobius ab.2| * |kernel X (ab.1*ab.2)|
            ≤ (1 * 1) * (2 / 3 : ℝ) :=
          mul_le_mul (mul_le_mul (restrictedMobius_abs_le_one _) (restrictedMobius_abs_le_one _)
            (abs_nonneg _) (by norm_num)) hker (abs_nonneg _) (by positivity)
        _ = _ := by norm_num
    _ = ((tailPairs X).card : ℝ) * (2 / 3) := by simp
    _ ≤ ((t : ℝ) * (1 + Real.log (t : ℝ))) * (2 / 3) :=
      mul_le_mul_of_nonneg_right (harmonic_pairs X hX) (by norm_num)
    _ ≤ ((8 * (d : ℝ)) * (6 * weight X)) * (2 / 3) := by
      have hnonneg : 0 ≤ 1 + Real.log (t : ℝ) := by
        have h : 1 ≤ (t : ℝ) := by exact_mod_cast ht
        linarith [Real.log_nonneg h]
      gcongr
    _ = _ := by dsimp [d]; ring

theorem elementaryTailBound_proved : ElementaryTailBound :=
  ⟨32, by norm_num, elementary_tail_32⟩

theorem garcia_from_identity_joint (hIdentity : SmallFactorIdentity) (hJoint : JointSignedEstimate) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ X : ℕ, 0 < X →
      |V X| ≤ M * (X : ℝ)^((1/2 : ℝ) + ε) :=
  garcia_conditional hIdentity elementaryTailBound_proved hJoint

#print axioms elementary_tail_32
#print axioms garcia_from_identity_joint

end GarciaRecurrenceAdapter
