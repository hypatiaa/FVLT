import SignedEdges
noncomputable section
open Finset Filter
namespace SignedArc

def phase (u : ℝ) : ℂ :=
  Complex.exp (((Real.log u / (4 * Real.log 3) - 1/8 : ℝ) : ℂ) * Complex.I)

theorem chord (x : ℝ) : ‖1 - Complex.exp (x * Complex.I)‖ ≤ |x| := by
  have h := @Real.abs_sin_le_abs (x/2)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hs
  have hc : Real.cos x = 1 - 2 * Real.sin (x/2)^2 := by
    have h2 := Real.cos_two_mul' (x/2)
    rw [show 2 * (x/2) = x by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (x/2)]
  have hn := Complex.norm_exp_ofReal_mul_I x
  have he := Complex.normSq_sub 1 (Complex.exp (x * Complex.I))
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hn, norm_one, one_mul, Complex.conj_re,
    Complex.exp_ofReal_mul_I_re, hc] at he
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  nlinarith

theorem arc (u : ℝ) (hu : 1 ≤ u) (hv : u ≤ 3) : ‖1 - phase u‖ ≤ 1/8 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have ha : 0 ≤ Real.log u / (4 * Real.log 3) :=
    div_nonneg (Real.log_nonneg hu) (by positivity)
  have hb : Real.log u / (4 * Real.log 3) ≤ 1/4 :=
    (div_le_iff₀ (by positivity : 0 < 4 * Real.log 3)).mpr
      (by linarith [Real.log_le_log (by linarith : 0 < u) hv])
  exact (chord _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

def term (m : ℕ) (z : ℂ) (j : ℕ) :=
  z^j * (1-z)^(2*m-j) * ((2*m).choose j : ℂ)
def P (m : ℕ) (z : ℂ) :=
  ∑ j ∈ range (2*m+1) with m ≤ j, term m z j

theorem tail (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (ha : ‖1-z‖ ≤ 1/8) :
    ‖1 - P m z‖ ≤ (1/2:ℝ)^m := by
  let R := range (2*m+1)
  let D := R.filter (fun j => ¬ m ≤ j)
  have split : P m z + ∑ j ∈ D, term m z j = 1 := by
    unfold P
    dsimp [D, R]
    rw [sum_filter_add_sum_filter_not]
    unfold term
    rw [← add_pow, add_sub_cancel, one_pow]
  have count : (∑ j ∈ R, ((2*m).choose j : ℝ)) = (4:ℝ)^m := by
    have h := add_pow (1:ℝ) 1 (2*m)
    simp only [one_pow, one_mul] at h
    rw [← show (2:ℝ)^2 = 4 by norm_num, ← pow_mul]
    norm_num [R] at h ⊢
    exact h.symm
  rw [show 1 - P m z = ∑ j ∈ D, term m z j from by rw [← split]; ring]
  calc
    _ ≤ ∑ j ∈ D, ‖term m z j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ D, (1/8:ℝ)^m * ((2*m).choose j : ℝ) := by
      apply sum_le_sum
      intro j hj
      have hj' := (mem_filter.mp hj).2
      simp only [term, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) ha _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) (by positivity)
    _ ≤ ∑ j ∈ R, (1/8:ℝ)^m * ((2*m).choose j : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := by rw [← mul_sum, count, ← mul_pow]; norm_num

theorem transfer {ι : Type} (s : Finset ι) (w : ι → ℂ) (u : ι → ℝ)
    (m : ℕ) (hu : ∀ i ∈ s, 1 ≤ u i ∧ u i ≤ 3) :
    ‖(∑ i ∈ s, w i) - ∑ i ∈ s, w i * P m (phase (u i))‖ ≤
      (∑ i ∈ s, ‖w i‖) * (1/2:ℝ)^m :=
  SignedEdges.recombine s w (fun i => phase (u i)) (P m) _ fun i hi =>
    tail m _ (Complex.norm_exp_ofReal_mul_I _) (arc _ (hu i hi).1 (hu i hi).2)

def coeff (m j k : ℕ) : ℂ :=
  (-1:ℂ)^k * ((2*m-j).choose k : ℂ) * ((2*m).choose j : ℂ)

theorem expandTerm (m j : ℕ) (z : ℂ) :
    term m z j = ∑ k ∈ range (2*m-j+1), coeff m j k * z^(j+k) := by
  unfold term
  rw [show 1-z = -z+1 by ring, add_pow, mul_sum, sum_mul]
  apply sum_congr rfl
  intro k _
  rw [neg_eq_neg_one_mul z, mul_pow, pow_add, one_pow]
  unfold coeff
  ring

def rot {ι : Type} (s : Finset ι) (w : ι → ℂ) (u : ι → ℝ) (k : ℕ) :=
  ∑ i ∈ s, w i * phase (u i) ^ k

def mix {ι : Type} (s : Finset ι) (w : ι → ℂ) (u : ι → ℝ) (m : ℕ) :=
  ∑ j ∈ range (2*m+1) with m ≤ j,
    ∑ k ∈ range (2*m-j+1), coeff m j k * rot s w u (j+k)

theorem together {ι : Type} (s : Finset ι) (w : ι → ℂ) (u : ι → ℝ) (m : ℕ) :
    mix s w u m = ∑ i ∈ s, w i * P m (phase (u i)) := by
  unfold mix P rot
  simp only [expandTerm, mul_sum]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  ring

theorem logTail (x d : ℝ) (hx : 2 ≤ x) (hd : d ≤ Real.log 2 / 2) :
    2 * (1/2:ℝ)^⌈x⌉₊ ≤ Real.exp (-d * x) := by
  have h : Real.log 2 > 0 := Real.log_pos (by norm_num)
  calc
    _ = Real.exp (Real.log 2 + (⌈x⌉₊:ℝ) * (-Real.log 2)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2), one_div]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_right (Nat.le_ceil x) h.le])

theorem necessary {ι : Type} (s : ℕ → Finset ι) (w : ℕ → ι → ℂ) (u : ℕ → ι → ℝ)
    (hu : ∀ n, ∀ i ∈ s n, 1 ≤ u n i ∧ u n i ≤ 3)
    (budget : ∀ n, (∑ i ∈ s n, ‖w n i‖) ≤ 2)
    (d : ℝ) (hd : 0 < d) (cap : d ≤ Real.log 2 / 2)
    (analytic : SignedEdges.spectralInput (fun n => ∑ i ∈ s n, w n i))
    (save : ∀ᶠ n in atTop, ‖mix (s n) (w n) (u n) ⌈Real.log n⌉₊‖ ≤
      Real.exp (-d * Real.log n)) :
    ∀ C : ℝ, ∃ H : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → H < ρ.im → C < SignedEdges.width ρ := by
  refine SignedEdges.zeroFree _ _ d hd analytic ?_ save
  have grow : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (eventually_ge_atTop 2)] with n hn
  simp only [together]
  exact (transfer _ _ _ _ (hu n)).trans
    ((mul_le_mul_of_nonneg_right (budget n) (by positivity)).trans (logTail _ _ hn cap))

def sites (n : ℕ) := (Ioc n (2*n)).filter fun x => x^2 ≤ 3*n^2 ∧ Nat.Coprime x 6
def pairs (n : ℕ) := sites n ×ˢ sites n
def addr (n : ℕ) (p : ℕ × ℕ) : ℝ := (p.1:ℝ)*p.2 / (n:ℝ)^2
def weight (n : ℕ) (p : ℕ × ℕ) : ℂ :=
  ((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) *
    (if 3*n^2 < 2*p.1*p.2 ∧ 2*p.1*p.2 ≤ 4*n^2 then 2 else 1) / (n:ℂ)^2

theorem inArc (n : ℕ) (p : ℕ × ℕ) (hp : p ∈ pairs n) :
    1 ≤ addr n p ∧ addr n p ≤ 3 := by
  simp only [pairs, sites, mem_product, mem_filter, mem_Ioc] at hp
  obtain ⟨⟨⟨hx,hh⟩,hx2,_⟩,⟨⟨hy,_⟩,hy2,_⟩⟩ := hp
  have hn : 0 < n := by omega
  have lo : n^2 ≤ p.1*p.2 := by rw [sq]; exact Nat.mul_le_mul hx.le hy.le
  have hi : p.1*p.2 ≤ 3*n^2 := by nlinarith [sq_nonneg ((p.1:ℤ)-p.2)]
  unfold addr
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast And.intro lo hi

theorem budget (n : ℕ) : (∑ p ∈ pairs n, ‖weight n p‖) ≤ 2 := by
  by_cases hn : n = 0
  · simp [hn, pairs, sites]
  have mu (a : ℕ) : ‖((ArithmeticFunction.moebius a : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_one (R := ℝ)]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))
  have hc : (sites n).card ≤ n := by
    have h := card_filter_le (Ioc n (2*n)) (fun x => x^2 ≤ 3*n^2 ∧ Nat.Coprime x 6)
    rw [Nat.card_Ioc] at h
    exact h.trans (by omega)
  calc
    _ ≤ ∑ _p ∈ pairs n, (2:ℝ)/(n:ℝ)^2 := by
      apply sum_le_sum
      intro p _
      simp only [weight, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := mul_le_mul (mu p.1) (mu p.2) (norm_nonneg _) zero_le_one
      split <;> norm_num at h ⊢ <;> linarith
    _ = ((sites n).card:ℝ)^2 * (2/(n:ℝ)^2) := by
      simp [pairs, sq]
    _ ≤ (n:ℝ)^2 * (2/(n:ℝ)^2) := by
      gcongr
    _ = 2 := by field_simp

def original (n : ℕ) := ∑ p ∈ pairs n, weight n p
def signed (n : ℕ) (m : ℕ) := mix (pairs n) (weight n) (addr n) m

theorem actual (n m : ℕ) :
    ‖original n - signed n m‖ ≤ 2 * (1/2:ℝ)^m := by
  unfold signed original
  rw [together]
  exact (transfer _ _ _ _ (inArc n)).trans (mul_le_mul_of_nonneg_right (budget n) (by positivity))

theorem actualNecessary (d : ℝ) (hd : 0 < d) (cap : d ≤ Real.log 2 / 2)
    (analytic : SignedEdges.spectralInput original)
    (save : ∀ᶠ n in atTop, ‖signed n ⌈Real.log n⌉₊‖ ≤ Real.exp (-d * Real.log n)) :
    ∀ C : ℝ, ∃ H : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → H < ρ.im → C < SignedEdges.width ρ :=
  necessary pairs weight addr inArc budget d hd cap analytic save

theorem constantCost (n : ℕ) (hn : 0 < n) :
    (n:ℝ)^2 * ‖original n - signed n ⌈2 * Real.log n / Real.log 2⌉₊‖ ≤ 2 := by
  let m := ⌈2 * Real.log n / Real.log 2⌉₊
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 2 * Real.log n ≤ (m:ℝ) * Real.log 2 :=
    (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have bound : (n:ℝ)^2 ≤ 2^m := by
    have h := Real.exp_le_exp.mpr hm
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2),
      two_mul, Real.exp_add, Real.exp_log (by positivity : (0:ℝ)<n), ← sq] at h
    exact h
  calc
    _ ≤ (2:ℝ)^m * (2 * (1/2:ℝ)^m) :=
      mul_le_mul bound (actual n m) (norm_nonneg _) (by positivity)
    _ = 2 := by rw [mul_left_comm, ← mul_pow]; norm_num

#print axioms constantCost
#print axioms inArc
#print axioms budget
#print axioms actual
#print axioms actualNecessary
#print axioms expandTerm
#print axioms together
#print axioms logTail
#print axioms necessary
#print axioms chord
#print axioms arc
#print axioms tail
#print axioms transfer
end SignedArc
