import FVLTDivisorIntegralSpinV1
import FVLTSpinSqrtNormalizationV1

/-! Prime-labelled complex normalization on actual divisor states. -/
namespace FVLT.DivisorSpinNormalizationV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1
open HasseWeightOperatorV1 SpinProductWeightsV1 SpinSqrtNormalizationV1
noncomputable section
variable {N : ℕ} [NeZero N]

def scale (p : ℕ) (d : Divisor N) : ℝ := entry (N.factorization p) (d.val.factorization p)

theorem scale_pos (p : ℕ) (d : Divisor N) : 0<scale p d :=
  entry_pos ((encode (NeZero.ne N) d).property p)

theorem scale_complex_ne_zero (p : ℕ) (d : Divisor N) : (scale p d:ℂ)≠0 := by
  exact_mod_cast (ne_of_gt (scale_pos p d))

def normalization (p : ℕ) : State (Divisor N) ≃ₗ[ℂ] State (Divisor N) where
  toFun x d := (scale p d:ℂ)*x d
  invFun x d := (scale p d:ℂ)⁻¹*x d
  left_inv x := by
    funext d
    change (scale p d:ℂ)⁻¹*((scale p d:ℂ)*x d)=x d
    rw [← mul_assoc,inv_mul_cancel₀ (scale_complex_ne_zero p d),one_mul]
  right_inv x := by
    funext d
    change (scale p d:ℂ)*((scale p d:ℂ)⁻¹*x d)=x d
    rw [← mul_assoc,mul_inv_cancel₀ (scale_complex_ne_zero p d),one_mul]
  map_add' x y := by funext d; change (scale p d:ℂ)*(x d+y d)=(scale p d:ℂ)*x d+(scale p d:ℂ)*y d; ring
  map_smul' c x := by funext d; change (scale p d:ℂ)*(c*x d)=c*((scale p d:ℂ)*x d); ring

theorem normalization_basis (p : ℕ) (d : Divisor N) :
    normalization p (basis d)=(scale p d:ℂ) • basis d := diagonal_basis _ d

theorem inverse_basis (p : ℕ) (d : Divisor N) :
    (normalization p).symm (basis d)=(scale p d:ℂ)⁻¹ • basis d := diagonal_basis _ d

def weightedHermitian (p : ℕ) (x y : State (Divisor N)) : ℂ :=
  ∑ d, (productWeight (N.factorization p) (d.val.factorization p):ℂ)*star (x d)*y d

theorem normalization_isometry (p : ℕ) (x y : State (Divisor N)) :
    FiniteMatrixAdjointV1.inner (normalization p x) (normalization p y)=weightedHermitian p x y := by
  apply Finset.sum_congr rfl
  intro d _
  change star ((scale p d:ℂ)*x d)*((scale p d:ℂ)*y d)=_
  rw [star_mul]
  simp only [Complex.star_def,Complex.conj_ofReal]
  have hr : (scale p d)^2=(productWeight (N.factorization p) (d.val.factorization p):ℝ) := entry_sq _ _
  have hc : (scale p d:ℂ)^2=(productWeight (N.factorization p) (d.val.factorization p):ℂ) := by
    exact_mod_cast hr
  calc
    _ = (scale p d:ℂ)^2*(star (x d)*y d) := by simp only [Complex.star_def]; ring
    _ = _ := by rw [hc]; simp only [Complex.star_def]; ring

def conjugate (p : ℕ) (A : State (Divisor N) →ₗ[ℂ] State (Divisor N)) :=
  (normalization p).toLinearMap*A*(normalization p).symm.toLinearMap

theorem conjugate_mul (p : ℕ) (A B : State (Divisor N) →ₗ[ℂ] State (Divisor N)) :
    conjugate p (A*B)=conjugate p A*conjugate p B := by
  apply LinearMap.ext; intro x
  change normalization p (A (B ((normalization p).symm x))) =
    normalization p (A ((normalization p).symm (normalization p (B ((normalization p).symm x)))))
  rw [LinearEquiv.symm_apply_apply]

theorem conjugate_sub (p : ℕ) (A B : State (Divisor N) →ₗ[ℂ] State (Divisor N)) :
    conjugate p (A-B)=conjugate p A-conjugate p B := by
  apply LinearMap.ext; intro x
  change normalization p (A ((normalization p).symm x)-B ((normalization p).symm x)) = _
  exact map_sub _ _ _

theorem conjugate_smul (p : ℕ) (c : ℂ) (A : State (Divisor N) →ₗ[ℂ] State (Divisor N)) :
    conjugate p (c • A)=c • conjugate p A := by
  apply LinearMap.ext; intro x
  change normalization p (c • A ((normalization p).symm x)) = _
  exact map_smul _ _ _

def raising (p : ℕ) := conjugate p (raiseOp (N:=N) p)
def lowering (p : ℕ) := conjugate p (DivisorIntegralSpinV1.weightedLower (N:=N) p)

theorem conjugate_weight (p : ℕ) : conjugate p (weightOp (N:=N) p)=weightOp p := by
  apply LinearMap.ext; intro x; funext d
  change (scale p d:ℂ)*((doubledWeight p d:ℂ)*((scale p d:ℂ)⁻¹*x d)) =
    (doubledWeight p d:ℂ)*x d
  have hd := scale_complex_ne_zero p d
  field_simp

theorem EF_commutator {p : ℕ} (hp : p.Prime) :
    raising (N:=N) p*lowering p-lowering p*raising p=weightOp p := by
  unfold raising lowering
  rw [← conjugate_mul,← conjugate_mul,← conjugate_sub,DivisorIntegralSpinV1.EF_commutator hp,conjugate_weight]

theorem HE_commutator {p : ℕ} (hp : p.Prime) :
    weightOp (N:=N) p*raising p-raising p*weightOp p=(2:ℂ) • raising p := by
  rw [← conjugate_weight p]
  unfold raising
  rw [← conjugate_mul,← conjugate_mul,← conjugate_sub,DivisorIntegralSpinV1.HE_commutator hp,conjugate_smul]

theorem HF_commutator {p : ℕ} (hp : p.Prime) :
    weightOp (N:=N) p*lowering p-lowering p*weightOp p=(-2:ℂ) • lowering p := by
  rw [← conjugate_weight p]
  unfold lowering
  rw [← conjugate_mul,← conjugate_mul,← conjugate_sub,DivisorIntegralSpinV1.HF_commutator hp,conjugate_smul]

end
end FVLT.DivisorSpinNormalizationV1
