import ScaleBridge
noncomputable section
namespace SignedCut.Scales.Sieve.Gram
open SignedCut.Scales.Dilation

def remVec (a p : ℕ → ℝ) := fun i => a i - p i

theorem rem_dot (n : ℕ) (a m p q : ℕ → ℝ)
    (ha : dot n (remVec a p) q = 0)
    (hm : dot n p (remVec m q) = 0) :
    dot n a m - dot n p q = dot n (remVec a p) (remVec m q) := by
  have id : dot n a m - dot n p q = dot n (remVec a p) (remVec m q) +
      dot n (remVec a p) q + dot n p (remVec m q) := by
    unfold dot remVec
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [ha, hm, add_zero] using id

theorem projected_bound (n : ℕ) (a m p q : ℕ → ℝ)
    (ha : dot n (remVec a p) q = 0)
    (hm : dot n p (remVec m q) = 0) :
    (dot n a m - dot n p q)^2 ≤ energy n (remVec a p) * energy n (remVec m q) := by
  rw [rem_dot n a m p q ha hm]
  simpa only [dot, energy, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (remVec a p) (remVec m q)

theorem test_budget (n : ℕ) (a m p q : ℕ → ℝ) (b : ℝ)
    (ha : dot n (remVec a p) q = 0)
    (hm : dot n p (remVec m q) = 0)
    (sign : dot n p q ≤ b)
    (budget : energy n (remVec a p) * energy n (remVec m q) ≤ (b - dot n p q)^2) :
    dot n a m ≤ b := by
  have h := (projected_bound n a m p q ha hm).trans budget
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr sign)] at h'
  linarith only [(le_abs_self _).trans h']

theorem projected_chain (x h n : ℕ) (c d e f : ℝ) :
    let a := A 2 x h
    let m := model x h
    let p := trend x h c d
    let q := trend x h e f
    dot n (remVec a p) q = 0 → dot n p (remVec m q) = 0 →
    dot n p q ≤ energy n a / 8 →
    energy n (remVec a p) * energy n (remVec m q) ≤ (energy n a / 8 - dot n p q)^2 →
    dot n a m ≤ energy n a / 8 := by
  dsimp only
  exact test_budget _ _ _ _ _ _

end SignedCut.Scales.Sieve.Gram
