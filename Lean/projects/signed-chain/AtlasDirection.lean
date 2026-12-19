import ProjectionBudget
import GramDominance
noncomputable section
namespace SignedCut.Scales.Sieve.Gram
open SignedCut.Scales.Dilation

/-- With Q the squared length of an extra direction, the quartic terms
cancel in the change of squared slack. The linear sign test is separate. -/
theorem slack_identity (g Q r t X Y : ℝ) :
    (g*Q-r*t)^2 - (X*Q-r^2)*(Y*Q-t^2) =
    Q * ((g^2-X*Y)*Q - 2*g*r*t + X*t^2 + Y*r^2) := by ring

/-- One extra direction after subtracting a shared projection.
The first inequality retains the signed product. The second says that
refinement cannot increase the old upper bound. -/
theorem refine_one (n : ℕ) (a m p q u : ℕ → ℝ)
    (ha : dot n (remVec a p) q = 0)
    (hm : dot n p (remVec m q) = 0)
    (hu : 0 < dot n u u) :
    let x := remVec a p
    let y := remVec m q
    let upper := dot n p q + (dot n x u * dot n y u +
      Real.sqrt (det n x u * det n y u)) / dot n u u
    dot n a m ≤ upper ∧ upper ≤ dot n p q + Real.sqrt (energy n x * energy n y) := by
  let x := remVec a p
  let y := remVec m q
  have h := Real.sqrt_le_sqrt (gram_bound n x y u)
  rw [Real.sqrt_sq_eq_abs] at h
  have z := (le_abs_self _).trans h
  constructor
  · apply sub_le_iff_le_add'.mp
    rw [rem_dot n a m p q ha hm]
    apply (le_div_iff₀ hu).mpr
    change dot n x y * dot n u u ≤ dot n x u * dot n y u + _
    linarith only [z]
  · apply add_le_add_right
    apply (div_le_iff₀ hu).mpr
    rw [mul_comm _ (dot n u u)]
    exact direct_comparison n x y u

/-- Rational certificate. No division by the new direction before
checking it is nonzero. Covers equality at the budget. -/
theorem extra_budget (n : ℕ) (a m p q u : ℕ → ℝ) (b : ℝ)
    (ha : dot n (remVec a p) q = 0)
    (hm : dot n p (remVec m q) = 0)
    (hu : 0 < dot n u u) :
    let x := remVec a p
    let y := remVec m q
    let g := b - dot n p q
    let r := dot n x u
    let t := dot n y u
    let Q := dot n u u
    0 ≤ g*Q-r*t →
    0 ≤ (g^2-energy n x*energy n y)*Q - 2*g*r*t +
         energy n x*t^2 + energy n y*r^2 →
    dot n a m ≤ b := by
  intro x y g r t Q hs hd
  have h := slack_identity g Q r t (energy n x) (energy n y)
  have h2 : det n x u * det n y u ≤ (g*Q-r*t)^2 :=
    sub_nonneg.mp (h.symm ▸ mul_nonneg (le_of_lt hu) hd : 0 ≤ (g*Q-r*t)^2 -
      (energy n x * Q - r^2)*(energy n y * Q - t^2))
  have h3 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hs] at h3
  apply (refine_one n a m p q u ha hm hu).1.trans
  apply le_sub_iff_add_le'.mp
  apply (div_le_iff₀ hu).mpr
  change r*t + Real.sqrt (det n x u * det n y u) ≤ g*Q
  linarith only [h3]

end SignedCut.Scales.Sieve.Gram
