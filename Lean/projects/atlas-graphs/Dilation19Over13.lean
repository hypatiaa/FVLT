import PrimePairSwap

open Finset PrimePairSwap

namespace Dilation19Over13

noncomputable section

/-- Primitive quadratic character χ₅ (D = 5). -/
def res5 (n : ℕ) : ℤ := if n = 1 ∨ n = 4 then 1 else if n = 0 then 0 else -1

def chi5 : QuadChar where
  val n := res5 (n % 5)
  map_one := by decide
  map_mul m n := by
    rw [Nat.mul_mod]
    exact (show ∀ i j : Fin 5, res5 ((i.val * j.val) % 5) = res5 i.val * res5 j.val by
      intro i j; fin_cases i <;> fin_cases j <;> decide)
      ⟨m % 5, Nat.mod_lt _ (by decide)⟩ ⟨n % 5, Nat.mod_lt _ (by decide)⟩
  val_cases n := by unfold res5; split_ifs <;> simp

/-- Admissible r: squarefree and coprime to 30 * 91 * 209 = 2·3·5·7·11·13·19 (with r ≥ 1). -/
def isAdm (r : ℕ) : Prop :=
  Squarefree r ∧ Nat.Coprime r (30 * 91 * 209)

instance decidableIsAdm (r : ℕ) : Decidable (isAdm r) := by
  unfold isAdm; infer_instance

/-- 1. Both actual D=5 coefficients: term(91*r) = +term(r), term(209*r) = +term(r),
    term(133*r) = -term(r), term(143*r) = -term(r), and visible sums both equal -term(r)! -/
lemma coprime_of_adm_dvd {r d : ℕ} (hadm : isAdm r) (hd : d ∣ 30 * 91 * 209) :
    Nat.Coprime r d :=
  hadm.2.coprime_dvd_right hd

lemma term_mul_of_adm {r m : ℕ} (hadm : isAdm r) (hm_dvd : m ∣ 30 * 91 * 209)
    (hm_cop6 : Nat.Coprime m 6) :
    term chi5 (m * r) = (ArithmeticFunction.moebius m : ℝ) * (chi5.val m : ℝ) * term chi5 r := by
  have hr6 : Nat.Coprime r 6 := coprime_of_adm_dvd hadm (by norm_num : 6 ∣ 30 * 91 * 209)
  have hmr6 : Nat.Coprime (m * r) 6 := hm_cop6.mul_left hr6
  have hmr_cop : Nat.Coprime m r := (coprime_of_adm_dvd hadm hm_dvd).symm
  unfold term
  rw [ite_eq_left hmr6, ite_eq_left hr6,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmr_cop,
      chi5.map_mul]
  push_cast; ring

lemma moebius_mul_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    ArithmeticFunction.moebius (p * q) = 1 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hq]
  norm_num

theorem coeffs_D5_exact {r : ℕ} (hadm : isAdm r) :
    term chi5 (91 * r) = term chi5 r ∧
    term chi5 (133 * r) = -term chi5 r ∧
    term chi5 (143 * r) = -term chi5 r ∧
    term chi5 (209 * r) = term chi5 r ∧
    (term chi5 (133 * r) + term chi5 (143 * r) + term chi5 (209 * r) = -term chi5 (91 * r)) ∧
    (term chi5 (91 * r) + term chi5 (133 * r) + term chi5 (143 * r) = -term chi5 (209 * r)) := by
  have hm91 : ArithmeticFunction.moebius 91 = 1 := by
    simpa using moebius_mul_primes (p := 7) (q := 13) (by norm_num) (by norm_num) (by norm_num)
  have hm133 : ArithmeticFunction.moebius 133 = 1 := by
    simpa using moebius_mul_primes (p := 7) (q := 19) (by norm_num) (by norm_num) (by norm_num)
  have hm143 : ArithmeticFunction.moebius 143 = 1 := by
    simpa using moebius_mul_primes (p := 11) (q := 13) (by norm_num) (by norm_num) (by norm_num)
  have hm209 : ArithmeticFunction.moebius 209 = 1 := by
    simpa using moebius_mul_primes (p := 11) (q := 19) (by norm_num) (by norm_num) (by norm_num)
  have hc91 : chi5.val 91 = 1 := by decide
  have hc133 : chi5.val 133 = -1 := by decide
  have hc143 : chi5.val 143 = -1 := by decide
  have hc209 : chi5.val 209 = 1 := by decide
  have h91 : term chi5 (91 * r) = term chi5 r := by
    rw [term_mul_of_adm hadm (by norm_num) (by decide), hm91, hc91]; norm_num
  have h133 : term chi5 (133 * r) = -term chi5 r := by
    rw [term_mul_of_adm hadm (by norm_num) (by decide), hm133, hc133]; norm_num
  have h143 : term chi5 (143 * r) = -term chi5 r := by
    rw [term_mul_of_adm hadm (by norm_num) (by decide), hm143, hc143]; norm_num
  have h209 : term chi5 (209 * r) = term chi5 r := by
    rw [term_mul_of_adm hadm (by norm_num) (by decide), hm209, hc209]; norm_num
  exact ⟨h91, h133, h143, h209, by linarith, by linarith⟩

/-- 2. Pointwise arithmetic obstruction: 19/13 dilation NEVER maps an admissible r to an integer! -/
theorem no_integer_19_over_13_map {r : ℕ} (hadm : isAdm r) : ¬ 13 ∣ 19 * r := by
  have h13r : Nat.Coprime r 13 := coprime_of_adm_dvd hadm (by norm_num : 13 ∣ 30 * 91 * 209)
  have hp13 : Nat.Prime 13 := by norm_num
  intro hd
  rcases hp13.dvd_mul.mp hd with h1 | h2
  · norm_num at h1
  · have h1 := Nat.dvd_gcd h2 dvd_rfl
    rw [h13r.gcd_eq_one] at h1
    norm_num at h1

/-- 3. Exact real-cutoff prefix sum A(Y), single slab W(Y) = A(Y/11) - A(Y/14), and
    two-slab missing sum T(X) = W(X/19) + W(X/13) = S_low(X) + S_high(X). -/
def Areal (Y : ℝ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 ⌊Y⌋₊).filter isAdm, term chi5 r

def Wreal (Y : ℝ) : ℝ :=
  Areal (Y / 11) - Areal (Y / 14)

def Treal (X : ℝ) : ℝ :=
  Wreal (X / 19) + Wreal (X / 13)

/-- Cross-term identity linking Treal(X)^2 to S_low^2 + S_high^2 + 2 * S_low * S_high. -/
theorem Treal_sq_cross_term (X : ℝ) :
    Treal X ^ 2 = Wreal (X / 19) ^ 2 + Wreal (X / 13) ^ 2 + 2 * (Wreal (X / 19) * Wreal (X / 13)) := by
  unfold Treal; ring

lemma Areal_zero_of_lt_one {Y : ℝ} (hY : Y < 1) : Areal Y = 0 := by
  unfold Areal
  have hfl : ⌊Y⌋₊ = 0 := Nat.floor_eq_zero.mpr hY
  rw [hfl]; simp

lemma Wreal_zero_of_lt_eleven {Y : ℝ} (hY : Y < 11) : Wreal Y = 0 := by
  unfold Wreal
  rw [Areal_zero_of_lt_one (by linarith), Areal_zero_of_lt_one (by linarith), sub_self]

/-- Exact 19/13 dilation step: W(Y) = T(13·Y) - W((13/19)·Y). -/
theorem Wreal_dilation_step (Y : ℝ) :
    Wreal Y = Treal (13 * Y) - Wreal ((13 / 19 : ℝ) * Y) := by
  unfold Treal
  have h1 : (13 * Y) / 13 = Y := by ring
  have h2 : (13 * Y) / 19 = (13 / 19 : ℝ) * Y := by ring
  rw [h1, h2]; ring

/-- Exact 14/11 dilation step: A(Z) = W(11·Z) + A((11/14)·Z). -/
theorem Areal_dilation_step (Z : ℝ) :
    Areal Z = Wreal (11 * Z) + Areal ((11 / 14 : ℝ) * Z) := by
  unfold Wreal
  have h1 : (11 * Z) / 11 = Z := by ring
  have h2 : (11 * Z) / 14 = (11 / 14 : ℝ) * Z := by ring
  rw [h1, h2]; ring

/-- Helper: general finite geometric-contraction transfer lemma on ℝ≥0!
    If |f(Y)| ≤ |g(c·Y)| + |f(α·Y)| with 0 < α < 1, f vanishes below Y₀ > 0, and |g(X)| ≤ C X^θ,
    then |f(Y)| ≤ (C * c^θ / (1 - α^θ)) * Y^θ for ALL Y ≥ 0! -/
lemma contraction_envelope_transfer
    {f g : ℝ → ℝ} {c α Y₀ C θ : ℝ}
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (hY₀ : 0 < Y₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hvan : ∀ Y : ℝ, Y < Y₀ → f Y = 0)
    (hstep : ∀ Y : ℝ, |f Y| ≤ |g (c * Y)| + |f (α * Y)|)
    (hg : ∀ X : ℝ, 0 ≤ X → |g X| ≤ C * X ^ θ) :
    ∀ Y : ℝ, 0 ≤ Y → |f Y| ≤ (C * c ^ θ / (1 - α ^ θ)) * Y ^ θ := by
  have hαθ_lt : α ^ θ < 1 := Real.rpow_lt_one hα0.le hα1 hθ
  have hdenom : 0 < 1 - α ^ θ := by linarith
  set K : ℝ := C * c ^ θ / (1 - α ^ θ)
  have hK_nn : 0 ≤ K := by positivity
  have hK_eq : C * c ^ θ + K * α ^ θ = K := by
    have hmul : K * (1 - α ^ θ) = C * c ^ θ := div_mul_cancel₀ _ (ne_of_gt hdenom)
    linarith
  -- Induction on number of contraction steps n needed to shrink Y below Y₀
  have hgen : ∀ n : ℕ, ∀ Y : ℝ, 0 ≤ Y → α ^ n * Y < Y₀ → |f Y| ≤ K * Y ^ θ := by
    intro n
    induction n with
    | zero =>
      intro Y hY hlt
      simp only [pow_zero, one_mul] at hlt
      rw [hvan Y hlt, abs_zero]
      positivity
    | succ n ih =>
      intro Y hY hlt
      have hlt' : α ^ n * (α * Y) < Y₀ := by
        calc α ^ n * (α * Y) = α ^ (n + 1) * Y := by rw [pow_succ]; ring
          _ < Y₀ := hlt
      have hIH := ih (α * Y) (by positivity) hlt'
      have hgY := hg (c * Y) (by positivity)
      have h1 := hstep Y
      have hc_pow : (c * Y) ^ θ = c ^ θ * Y ^ θ := Real.mul_rpow hc.le hY
      have hα_pow : (α * Y) ^ θ = α ^ θ * Y ^ θ := Real.mul_rpow hα0.le hY
      calc |f Y| ≤ |g (c * Y)| + |f (α * Y)| := h1
        _ ≤ C * (c * Y) ^ θ + K * (α * Y) ^ θ := add_le_add hgY hIH
        _ = C * (c ^ θ * Y ^ θ) + K * (α ^ θ * Y ^ θ) := by rw [hc_pow, hα_pow]
        _ = (C * c ^ θ + K * α ^ θ) * Y ^ θ := by ring
        _ = K * Y ^ θ := by rw [hK_eq]
  intro Y hY
  by_cases hYlt : Y < Y₀
  · rw [hvan Y hYlt, abs_zero]; positivity
  · have hYpos : 0 < Y := by linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hY₀ hYpos) hα1
    have hmul : α ^ n * Y < Y₀ := (lt_div_iff₀ hYpos).mp hn
    exact hgen n Y hY hmul

/-- 4. Exact quantitative transfer (Theorem 1):
    19/13 dilation NEVER improves the power-saving exponent — |T(X)| ≤ C X^θ implies |W(Y)| ≤ K₁ Y^θ! -/
theorem Wreal_bound_of_Treal_bound {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    (hT : ∀ X : ℝ, 0 ≤ X → |Treal X| ≤ C * X ^ θ) :
    ∀ Y : ℝ, 0 ≤ Y →
      |Wreal Y| ≤ (C * (13 : ℝ) ^ θ / (1 - (13 / 19 : ℝ) ^ θ)) * Y ^ θ := by
  apply contraction_envelope_transfer (f := Wreal) (g := Treal)
    (c := 13) (α := 13 / 19) (Y₀ := 11) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hC hθ (fun Y h => Wreal_zero_of_lt_eleven h) _ hT
  intro Y
  calc |Wreal Y| = |Treal (13 * Y) + (-Wreal ((13 / 19 : ℝ) * Y))| := by
          rw [Wreal_dilation_step Y]; ring_nf
    _ ≤ |Treal (13 * Y)| + |-Wreal ((13 / 19 : ℝ) * Y)| := abs_add_le _ _
    _ = |Treal (13 * Y)| + |Wreal ((13 / 19 : ℝ) * Y)| := by rw [abs_neg]

/-- 5. Exact double-telescoping quantitative transfer (Theorem 2 — quasi-GRH barrier):
    |T(X)| ≤ C X^θ transfers ALL THE WAY to the full admissible Mertens sum |A(Z)| ≤ K₂ Z^θ! -/
theorem Areal_bound_of_Treal_bound {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    (hT : ∀ X : ℝ, 0 ≤ X → |Treal X| ≤ C * X ^ θ) :
    ∀ Z : ℝ, 0 ≤ Z →
      |Areal Z| ≤
        ((C * (13 : ℝ) ^ θ / (1 - (13 / 19 : ℝ) ^ θ)) * (11 : ℝ) ^ θ / (1 - (11 / 14 : ℝ) ^ θ)) *
          Z ^ θ := by
  have hW := Wreal_bound_of_Treal_bound hC hθ hT
  have hαθ : (13 / 19 : ℝ) ^ θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hθ
  have hK1_nn : 0 ≤ C * (13 : ℝ) ^ θ / (1 - (13 / 19 : ℝ) ^ θ) :=
    div_nonneg (by positivity) (by linarith)
  apply contraction_envelope_transfer (f := Areal) (g := Wreal)
    (c := 11) (α := 11 / 14) (Y₀ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hK1_nn hθ (fun Z h => Areal_zero_of_lt_one h) _ hW
  intro Z
  rw [Areal_dilation_step Z]
  exact abs_add_le _ _

/-- 6. Concrete arithmetic reinforcement witness at X = 4000:
    low slab (4000/266, 4000/209] = {17} gives S_low = +1;
    high slab (4000/182, 4000/143] = {23} gives S_high = +1;
    cross term = +1 > 0 and T(4000) = +2 (strict reinforcement, T^2 = 4 > 2 = |M|)! -/
theorem reinforcement_witness_4000 :
    Wreal ((4000 : ℝ) / 19) = 1 ∧
    Wreal ((4000 : ℝ) / 13) = 1 ∧
    Treal 4000 = 2 ∧
    0 < Wreal ((4000 : ℝ) / 19) * Wreal ((4000 : ℝ) / 13) := by
  have hfl1 : ⌊(4000 : ℝ) / 19 / 11⌋₊ = 19 := by
    rw [Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfl2 : ⌊(4000 : ℝ) / 19 / 14⌋₊ = 15 := by
    rw [Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfl3 : ⌊(4000 : ℝ) / 13 / 11⌋₊ = 27 := by
    rw [Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfl4 : ⌊(4000 : ℝ) / 13 / 14⌋₊ = 21 := by
    rw [Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hW_diff : ∀ a b : ℕ, a ≤ b →
      (∑ r ∈ (Finset.Icc 1 b).filter isAdm, term chi5 r) -
      (∑ r ∈ (Finset.Icc 1 a).filter isAdm, term chi5 r) =
      ∑ r ∈ (Finset.Ioc a b).filter isAdm, term chi5 r := by
    intro a b hab
    have hdisj : Disjoint ((Finset.Icc 1 a).filter isAdm) ((Finset.Ioc a b).filter isAdm) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hunion : (Finset.Icc 1 a).filter isAdm ∪ (Finset.Ioc a b).filter isAdm =
        (Finset.Icc 1 b).filter isAdm := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro (⟨⟨h1, h2⟩, ha⟩ | ⟨⟨h1, h2⟩, ha⟩) <;> exact ⟨⟨by omega, by omega⟩, ha⟩
      · rintro ⟨⟨h1, h2⟩, ha⟩
        by_cases hle : r ≤ a
        · exact Or.inl ⟨⟨h1, hle⟩, ha⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, ha⟩
    rw [← hunion, Finset.sum_union hdisj]; ring
  have hset_low : (Finset.Ioc 15 19).filter isAdm = {17} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, ha⟩
      have : r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exfalso; exact (by decide : ¬ Nat.Coprime 16 (30 * 91 * 209)) ha.2
      · rfl
      · exfalso; exact (by decide : ¬ Nat.Coprime 18 (30 * 91 * 209)) ha.2
      · exfalso; exact (by decide : ¬ Nat.Coprime 19 (30 * 91 * 209)) ha.2
    · rintro rfl; exact ⟨by omega, ⟨(by norm_num : Nat.Prime 17).squarefree, by decide⟩⟩
  have hset_high : (Finset.Ioc 21 27).filter isAdm = {23} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, ha⟩
      have : r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact (by decide : ¬ Nat.Coprime 22 (30 * 91 * 209)) ha.2
      · rfl
      · exfalso; exact (by decide : ¬ Nat.Coprime 24 (30 * 91 * 209)) ha.2
      · exfalso; exact (by decide : ¬ Nat.Coprime 25 (30 * 91 * 209)) ha.2
      · exfalso; exact (by decide : ¬ Nat.Coprime 26 (30 * 91 * 209)) ha.2
      · exfalso; exact (by decide : ¬ Nat.Coprime 27 (30 * 91 * 209)) ha.2
    · rintro rfl; exact ⟨by omega, ⟨(by norm_num : Nat.Prime 23).squarefree, by decide⟩⟩
  have ht17 : term chi5 17 = 1 := by
    unfold term
    rw [ite_eq_left (by decide : Nat.Coprime 17 6),
        ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 17),
        (by decide : chi5.val 17 = -1)]
    norm_num
  have ht23 : term chi5 23 = 1 := by
    unfold term
    rw [ite_eq_left (by decide : Nat.Coprime 23 6),
        ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 23),
        (by decide : chi5.val 23 = -1)]
    norm_num
  have hWlow : Wreal ((4000 : ℝ) / 19) = 1 := by
    unfold Wreal Areal; rw [hfl1, hfl2, hW_diff 15 19 (by norm_num), hset_low]; simp [ht17]
  have hWhigh : Wreal ((4000 : ℝ) / 13) = 1 := by
    unfold Wreal Areal; rw [hfl3, hfl4, hW_diff 21 27 (by norm_num), hset_high]; simp [ht23]
  refine ⟨hWlow, hWhigh, by unfold Treal; linarith, by rw [hWlow, hWhigh]; norm_num⟩

#print axioms coeffs_D5_exact
#print axioms no_integer_19_over_13_map
#print axioms Treal_sq_cross_term
#print axioms Wreal_dilation_step
#print axioms Areal_dilation_step
#print axioms Wreal_bound_of_Treal_bound
#print axioms Areal_bound_of_Treal_bound
#print axioms reinforcement_witness_4000

end
end Dilation19Over13
