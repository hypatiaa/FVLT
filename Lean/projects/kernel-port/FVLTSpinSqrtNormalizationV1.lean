import FVLTSpinBinomialWeightsV1
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Explicit real square-root normalization and inverse. The map is an isometry
from a declared weighted form to the ordinary form, not unitary for one fixed form. -/
namespace FVLT.SpinSqrtNormalizationV1
open SpinProductWeightsV1 SpinBinomialWeightsV1
noncomputable section

abbrev RealState (a : ℕ) := Fin (a+1) → ℝ
def entry (a k : ℕ) : ℝ := Real.sqrt (productWeight a k:ℝ)

theorem entry_pos {a k : ℕ} (h : k≤a) : 0<entry a k := by
  apply Real.sqrt_pos.mpr
  exact_mod_cast product_pos h

theorem entry_ne_zero {a k : ℕ} (h : k≤a) : entry a k≠0 := ne_of_gt (entry_pos h)

theorem entry_sq (a k : ℕ) : entry a k^2=(productWeight a k:ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem entry_zero (a : ℕ) : entry a 0=1 := by simp [entry,product_zero]

theorem entry_succ (a k : ℕ) :
    entry a (k+1)=Real.sqrt (edge a k:ℝ)*entry a k := by
  unfold entry
  rw [product_succ,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]

theorem raising_ratio {a k : ℕ} (h : k<a) :
    entry a (k+1)/entry a k=Real.sqrt (edge a k:ℝ) := by
  rw [entry_succ]
  exact mul_div_cancel_right₀ _ (entry_ne_zero (Nat.le_of_lt h))

theorem lowering_ratio {a k : ℕ} (h : k<a) :
    (edge a k:ℝ)*entry a k/entry a (k+1)=Real.sqrt (edge a k:ℝ) := by
  have hd := entry_ne_zero (Nat.le_of_lt h)
  have hc : Real.sqrt (edge a k:ℝ)≠0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    exact_mod_cast edge_pos h
  have hs := Real.sq_sqrt (Nat.cast_nonneg (edge a k):0≤(edge a k:ℝ))
  rw [entry_succ]
  apply (div_eq_iff (mul_ne_zero hc hd)).mpr
  calc
    _ = Real.sqrt (edge a k:ℝ)^2*entry a k := by rw [hs]
    _ = _ := by ring

def normalization (a : ℕ) : RealState a ≃ₗ[ℝ] RealState a where
  toFun x k := entry a k.val*x k
  invFun x k := (entry a k.val)⁻¹*x k
  left_inv x := by
    funext k
    change (entry a k.val)⁻¹*(entry a k.val*x k)=x k
    rw [← mul_assoc,inv_mul_cancel₀ (entry_ne_zero (by omega)),one_mul]
  right_inv x := by
    funext k
    change entry a k.val*((entry a k.val)⁻¹*x k)=x k
    rw [← mul_assoc,mul_inv_cancel₀ (entry_ne_zero (by omega)),one_mul]
  map_add' x y := by funext k; change entry a k.val*(x k+y k)=entry a k.val*x k+entry a k.val*y k; ring
  map_smul' c x := by
    funext k
    change entry a k.val*(c*x k)=c*(entry a k.val*x k)
    ring

theorem normalization_apply (a : ℕ) (x : RealState a) (k : Fin (a+1)) :
    normalization a x k=entry a k.val*x k := rfl

theorem normalization_inverse_apply (a : ℕ) (x : RealState a) (k : Fin (a+1)) :
    (normalization a).symm x k=(entry a k.val)⁻¹*x k := rfl

def ordinaryForm (a : ℕ) (x y : RealState a) : ℝ := ∑ k, x k*y k
def realWeightedForm (a : ℕ) (x y : RealState a) : ℝ :=
  ∑ k, (productWeight a k.val:ℝ)*x k*y k

theorem normalization_isometry (a : ℕ) (x y : RealState a) :
    ordinaryForm a (normalization a x) (normalization a y)=realWeightedForm a x y := by
  apply Finset.sum_congr rfl
  intro k _
  change (entry a k.val*x k)*(entry a k.val*y k)=_
  calc
    _ = entry a k.val^2*(x k*y k) := by ring
    _ = (productWeight a k.val:ℝ)*x k*y k := by rw [entry_sq]; ring

end
end FVLT.SpinSqrtNormalizationV1
