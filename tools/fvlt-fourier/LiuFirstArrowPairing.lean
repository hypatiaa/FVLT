import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace FVLT.LiuFirstArrow

/-- Liu §44.1 at one marked vector. Given the adjoint identity, testing the Gram
identity against every source vector is equivalent to the scaled return at y. -/
theorem weighted_iff_return_at
    {W U : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (A : W →ₗ[ℂ] U) (B V : W →ₗ[ℂ] W) (y : W)
    {w b : ℂ} (C : ℂ) (hw : w ≠ 0) (hb : b ≠ 0)
    (hadj : ∀ x : W, inner ℂ x (B y) = inner ℂ (A x) (A y)) :
    (∀ x : W, w * inner ℂ (A x) (A y) = C / b * inner ℂ x (V y)) ↔
      B y = (C / (w * b)) • V y := by
  constructor
  · intro gram
    apply ext_inner_left ℂ
    intro x
    rw [inner_smul_right, hadj x]
    have h := gram x
    field_simp [hw, hb] at h ⊢
    linear_combination h
  · intro ret x
    rw [← hadj x, ret, inner_smul_right]
    field_simp [hw, hb]

end FVLT.LiuFirstArrow

#print axioms FVLT.LiuFirstArrow.weighted_iff_return_at
