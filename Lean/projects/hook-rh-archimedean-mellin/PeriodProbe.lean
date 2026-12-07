import Mathlib.Analysis.InnerProductSpace.Basic

/-! A real scalar radial moment cannot itself encode every complex period probe. -/

namespace RelativeFock

variable {U E : Type*} [AddCommGroup U] [Module ℂ U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Rotate the probe given by the image vector by `I`. It detects a strictly
negative imaginary component with Mathlib's inner-product convention. -/
theorem exists_nonreal_period_probe (T : U →ₗ[ℂ] E) (hT : Function.Injective T)
    {y : U} (hy : y ≠ 0) :
    ∃ ζ : E, (inner ℂ ζ (T y)).im < 0 := by
  have hTy : T y ≠ 0 := by
    intro h
    exact hy (hT (h.trans T.map_zero.symm))
  refine ⟨Complex.I • T y, ?_⟩
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
  have hnorm := norm_pos_iff.mpr hTy
  simp [pow_two, Complex.mul_im]
  positivity

end RelativeFock

#print axioms RelativeFock.exists_nonreal_period_probe
