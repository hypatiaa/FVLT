import ScaleTone
namespace NearTone
open Finset

-- The two moving edges have unequal absolute weights.
theorem edgeGap (A B : ℂ) (ha : ‖A‖ = 3/2) (hb : ‖B‖ = 2) :
    1/2 ≤ ‖B-A‖ := by
  have h := norm_sub_le (B-A) (-A)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
  linarith

theorem edgeCoeff (A B c : ℂ) (ha : ‖A‖ = 3/2) (hb : ‖B‖ = 2) :
    ‖c‖^2/2 ≤ ‖(B-A)*c^2‖ := by
  rw [norm_mul, norm_pow]
  nlinarith [mul_le_mul_of_nonneg_right (edgeGap A B ha hb) (sq_nonneg ‖c‖)]

-- Same-direction normalization suppresses disjoint clusters.
theorem cross (a b X Y d : ℝ)
    (hx : a^2 ≤ d*X) (hy : b^2 ≤ d*Y) (hd : 0 ≤ d) :
    a*b ≤ d*max X Y := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_left X Y) hd
  have h2 := mul_le_mul_of_nonneg_left (le_max_right X Y) hd
  nlinarith [sq_nonneg (a-b)]

theorem phaseTop (a b t : ℝ) (ha : a ≤ t) (hb : b ≤ t) :
    a+b=2*t ↔ a=t ∧ b=t := by
  constructor
  · exact DoubleTone.uniqueTop a b t ha hb
  · rintro ⟨rfl,rfl⟩
    ring

theorem productIsolation (s : Finset ℕ) (f : ℕ → ℂ) (i : ℕ) (hi : i ∈ s) :
    (∏ j ∈ s.erase i, f j) * f i = ∏ j ∈ s, f j := by
  exact prod_erase_mul _ _ hi

theorem shiftCost (a b r : ℂ) (M : ℝ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hr : ‖r‖ ≤ 1) : ‖a-r*b‖ ≤ 2*M := by
  have h := norm_sub_le a (r*b)
  rw [norm_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right hr (norm_nonneg b)]

theorem timeMix (A B : ℂ) :
    ‖A+B‖^2 = ‖A‖^2 + ‖B‖^2 + 2*(A*star B).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem exponent (x y : ℝ) (h : x = (3/4)*y) :
    2*x + y = (5/2)*y := by linarith

-- Index the distinct limiting frequencies after collecting polynomial coefficients.
theorem topSum (s : Finset ℕ) (ω : ℕ → ℝ) (c : ℕ → ℂ) (i : ℕ) (hi : i ∈ s)
    (top : ∀ j ∈ s, j ≠ i → ω j < ω i) :
    (∑ j ∈ s, ∑ k ∈ s, if ω j + ω k = 2 * ω i then c j * c k else 0) =
      (c i)^2 := by
  have le : ∀ j ∈ s, ω j ≤ ω i := by
    intro j hj
    by_cases eq : j=i
    · exact le_of_eq (congrArg ω eq)
    · exact (top j hj eq).le
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [Finset.sum_eq_single_of_mem i hi]
    · rw [ite_eq_left (by ring : ω i + ω i = 2 * ω i), sq]
    · intro k hk hki
      exact ite_eq_right (by linarith [top k hk hki])
  · intro j hj hji
    apply Finset.sum_eq_zero
    intro k hk
    exact ite_eq_right (by linarith [top j hj hji, le k hk])

theorem topSurvives (s : Finset ℕ) (ω : ℕ → ℝ) (c : ℕ → ℂ) (i : ℕ) (hi : i ∈ s)
    (top : ∀ j ∈ s, j ≠ i → ω j < ω i) (hc : c i ≠ 0)
    (A B : ℂ) (ha : ‖A‖ = 3/2) (hb : ‖B‖ = 2) :
    0 < ‖(B-A) * (∑ j ∈ s, ∑ k ∈ s,
      if ω j + ω k = 2 * ω i then c j * c k else 0)‖ := by
  rw [topSum s ω c i hi top]
  have : 0 < ‖c i‖ := norm_pos_iff.mpr hc
  exact lt_of_lt_of_le (by positivity) (edgeCoeff A B (c i) ha hb)

end NearTone
#print axioms NearTone.topSum
#print axioms NearTone.topSurvives
#print axioms NearTone.edgeGap
#print axioms NearTone.edgeCoeff
#print axioms NearTone.cross
#print axioms NearTone.phaseTop
#print axioms NearTone.productIsolation
#print axioms NearTone.shiftCost
#print axioms NearTone.timeMix
#print axioms NearTone.exponent
