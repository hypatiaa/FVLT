import FVLTPrimeCoordinateMovesV1
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

namespace FVLT.PrimeTensorRealizationV1
open DivisorAtlasV1 FinitePrimeProductV1 FiniteMatrixAdjointV1 FullPrimeCoordinateStatesV1
open PrimeCoordinateMovesV1
open scoped TensorProduct
noncomputable section
variable {N : ℕ} [NeZero N]

abbrev Factor (N : ℕ) (p : PrimeIndex N) := Fin (N.factorization p.val+1) → ℂ
abbrev TensorSpace (N : ℕ) := ⨂[ℂ] p : PrimeIndex N, Factor N p

def tensorBasis : Module.Basis (Box N) ℂ (TensorSpace N) :=
  Basis.piTensorProduct (fun p : PrimeIndex N => Pi.basisFun ℂ (Fin (N.factorization p.val+1)))

def tensorEquiv : TensorSpace N ≃ₗ[ℂ] BoxState N := tensorBasis.equivFun

omit [NeZero N] in
theorem tensor_pure (f : (p : PrimeIndex N) → Factor N p) :
    tensorEquiv (PiTensorProduct.tprod ℂ f)=productState f := by
  funext b
  simp [tensorEquiv,tensorBasis,productState,Module.Basis.equivFun_apply]

omit [NeZero N] in
theorem tensor_basis_image (b : Box N) : tensorEquiv (tensorBasis b)=basis b := by
  funext c
  simp [tensorEquiv,basis,Pi.single_apply,eq_comm]

omit [NeZero N] in
theorem tensor_basis_pure (b : Box N) :
    tensorBasis b=PiTensorProduct.tprod ℂ (fun p => basis (b p)) := by
  simp [tensorBasis,Pi.basisFun_apply,basis]

def tensorToDivisor : TensorSpace N ≃ₗ[ℂ] State (Divisor N) :=
  tensorEquiv.trans stateEquiv.symm

theorem tensor_to_divisor_basis (d : Divisor N) :
    tensorToDivisor (tensorBasis (coordinateEquiv d))=basis d := by
  change stateEquiv.symm (tensorEquiv (tensorBasis (coordinateEquiv d)))=basis d
  rw [tensor_basis_image,← state_basis,stateEquiv.symm_apply_apply]

def tensorInner (x y : TensorSpace N) : ℂ :=
  FiniteMatrixAdjointV1.inner (tensorEquiv x) (tensorEquiv y)

omit [NeZero N] in
theorem tensor_pure_inner (f g : (p : PrimeIndex N) → Factor N p) :
    tensorInner (PiTensorProduct.tprod ℂ f) (PiTensorProduct.tprod ℂ g)=
      ∏ p, FiniteMatrixAdjointV1.inner (f p) (g p) := by
  unfold tensorInner
  rw [tensor_pure,tensor_pure]
  change (∑ b : Box N, star (∏ p, f p (b p))*(∏ p, g p (b p)))=_
  simp only [star_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun p k => star (f p k)*g p k)).symm

theorem tensor_divisor_inner (x y : TensorSpace N) :
    FiniteMatrixAdjointV1.inner (tensorToDivisor x) (tensorToDivisor y)=tensorInner x y := by
  have h := state_inner (tensorToDivisor x) (tensorToDivisor y)
  change FiniteMatrixAdjointV1.inner (stateEquiv (stateEquiv.symm (tensorEquiv x)))
    (stateEquiv (stateEquiv.symm (tensorEquiv y)))=_ at h
  simp only [LinearEquiv.apply_symm_apply] at h
  exact h.symm

def tensorNormSq (x : TensorSpace N) : ℝ := normSq (tensorEquiv x)

omit [NeZero N] in
theorem tensor_inner_self (x : TensorSpace N) : tensorInner x x=(tensorNormSq x:ℂ) :=
  inner_self _

omit [NeZero N] in
theorem tensor_norm_nonneg (x : TensorSpace N) : 0≤tensorNormSq x := normSq_nonneg _

omit [NeZero N] in
theorem tensor_norm_pos (x : TensorSpace N) (hx : x≠0) : 0<tensorNormSq x := by
  apply normSq_pos
  intro h
  apply hx
  apply tensorEquiv.injective
  simpa using h

theorem tensor_divisor_normSq (x : TensorSpace N) : normSq (tensorToDivisor x)=tensorNormSq x := by
  have h := state_normSq (tensorToDivisor x)
  change normSq (stateEquiv (stateEquiv.symm (tensorEquiv x)))=_ at h
  simp only [LinearEquiv.apply_symm_apply] at h
  exact h.symm

def tensorRaising (p : PrimeIndex N) : TensorSpace N →ₗ[ℂ] TensorSpace N :=
  tensorBasis.constr ℂ (fun b => if h : (b p).val<N.factorization p.val then
    (edgeCoefficient p b:ℂ) • tensorBasis (up p b h) else 0)
def tensorLowering (p : PrimeIndex N) : TensorSpace N →ₗ[ℂ] TensorSpace N :=
  tensorBasis.constr ℂ (fun b => if h : 0<(b p).val then
    (edgeCoefficient p (down p b h):ℂ) • tensorBasis (down p b h) else 0)
def tensorWeight (p : PrimeIndex N) : TensorSpace N →ₗ[ℂ] TensorSpace N :=
  tensorBasis.constr ℂ (fun b => (((2*((b p).val:ℤ)-(N.factorization p.val:ℤ):ℤ):ℂ)) • tensorBasis b)

omit [NeZero N] in
theorem tensor_raising_basis (p : PrimeIndex N) (b : Box N) :
    tensorRaising p (tensorBasis b)=if h : (b p).val<N.factorization p.val then
      (edgeCoefficient p b:ℂ) • tensorBasis (up p b h) else 0 := by exact tensorBasis.constr_basis ℂ _ b

omit [NeZero N] in
theorem tensor_lowering_basis (p : PrimeIndex N) (b : Box N) :
    tensorLowering p (tensorBasis b)=if h : 0<(b p).val then
      (edgeCoefficient p (down p b h):ℂ) • tensorBasis (down p b h) else 0 := by exact tensorBasis.constr_basis ℂ _ b

omit [NeZero N] in
theorem tensor_weight_basis (p : PrimeIndex N) (b : Box N) :
    tensorWeight p (tensorBasis b)=(((2*((b p).val:ℤ)-(N.factorization p.val:ℤ):ℤ):ℂ)) • tensorBasis b := by
  exact tensorBasis.constr_basis ℂ _ b

omit [NeZero N] in
theorem tensor_raising_intertwines (p : PrimeIndex N) :
    tensorEquiv.toLinearMap ∘ₗ tensorRaising p=coordinateRaising p ∘ₗ tensorEquiv.toLinearMap := by
  apply tensorBasis.ext
  intro b
  change tensorEquiv (tensorRaising p (tensorBasis b))=coordinateRaising p (tensorEquiv (tensorBasis b))
  rw [tensor_raising_basis,tensor_basis_image]
  by_cases h : (b p).val<N.factorization p.val
  · simp only [h,↓reduceDIte]
    rw [map_smul,tensor_basis_image,coordinate_raise_basis p b h]
  · simp only [h,↓reduceDIte,map_zero]
    rw [coordinate_raise_blocked p b h]

omit [NeZero N] in
theorem tensor_lowering_intertwines (p : PrimeIndex N) :
    tensorEquiv.toLinearMap ∘ₗ tensorLowering p=coordinateLowering p ∘ₗ tensorEquiv.toLinearMap := by
  apply tensorBasis.ext
  intro b
  change tensorEquiv (tensorLowering p (tensorBasis b))=coordinateLowering p (tensorEquiv (tensorBasis b))
  rw [tensor_lowering_basis,tensor_basis_image]
  by_cases h : 0<(b p).val
  · simp only [h,↓reduceDIte]
    rw [map_smul,tensor_basis_image,coordinate_lower_basis p b h]
  · simp only [h,↓reduceDIte,map_zero]
    rw [coordinate_lower_blocked p b h]

omit [NeZero N] in
theorem tensor_weight_intertwines (p : PrimeIndex N) :
    tensorEquiv.toLinearMap ∘ₗ tensorWeight p=coordinateWeight p ∘ₗ tensorEquiv.toLinearMap := by
  apply tensorBasis.ext
  intro b
  change tensorEquiv (tensorWeight p (tensorBasis b))=coordinateWeight p (tensorEquiv (tensorBasis b))
  rw [tensor_weight_basis,map_smul,tensor_basis_image]
  exact (HasseWeightOperatorV1.diagonal_basis
    (fun c : Box N => (((2*((c p).val:ℤ)-(N.factorization p.val:ℤ):ℤ):ℂ))) b).symm

theorem compose_intertwiner
    (A : State (Divisor N) →ₗ[ℂ] State (Divisor N))
    (B : BoxState N →ₗ[ℂ] BoxState N) (C : TensorSpace N →ₗ[ℂ] TensorSpace N)
    (ha : stateEquiv.toLinearMap ∘ₗ A=B ∘ₗ stateEquiv.toLinearMap)
    (hc : tensorEquiv.toLinearMap ∘ₗ C=B ∘ₗ tensorEquiv.toLinearMap) :
    tensorToDivisor.toLinearMap ∘ₗ C=A ∘ₗ tensorToDivisor.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply stateEquiv.injective
  have he (t : TensorSpace N) : stateEquiv (tensorToDivisor t)=tensorEquiv t :=
    stateEquiv.apply_symm_apply (tensorEquiv t)
  change stateEquiv (tensorToDivisor (C x))=stateEquiv (A (tensorToDivisor x))
  rw [he]
  have ha' := congrArg (fun L : State (Divisor N) →ₗ[ℂ] BoxState N => L (tensorToDivisor x)) ha
  change stateEquiv (A (tensorToDivisor x))=B (stateEquiv (tensorToDivisor x)) at ha'
  rw [he] at ha'
  have hc' := congrArg (fun L : TensorSpace N →ₗ[ℂ] BoxState N => L x) hc
  exact hc'.trans ha'.symm

theorem tensor_raising_actual (p : PrimeIndex N) :
    tensorToDivisor.toLinearMap ∘ₗ tensorRaising p=
      DivisorSpinNormalizationV1.raising p.val ∘ₗ tensorToDivisor.toLinearMap :=
  compose_intertwiner _ _ _ (raising_intertwines p) (tensor_raising_intertwines p)

theorem tensor_lowering_actual (p : PrimeIndex N) :
    tensorToDivisor.toLinearMap ∘ₗ tensorLowering p=
      DivisorSpinNormalizationV1.lowering p.val ∘ₗ tensorToDivisor.toLinearMap :=
  compose_intertwiner _ _ _ (lowering_intertwines p) (tensor_lowering_intertwines p)

theorem tensor_weight_actual (p : PrimeIndex N) :
    tensorToDivisor.toLinearMap ∘ₗ tensorWeight p=
      HasseWeightOperatorV1.weightOp p.val ∘ₗ tensorToDivisor.toLinearMap :=
  compose_intertwiner _ _ _ (weight_intertwines p) (tensor_weight_intertwines p)

theorem tensor_adjoint (p : PrimeIndex N) (x y : TensorSpace N) :
    tensorInner (tensorRaising p x) y=tensorInner x (tensorLowering p y) := by
  rw [← tensor_divisor_inner,← tensor_divisor_inner]
  have he := congrArg (fun L : TensorSpace N →ₗ[ℂ] State (Divisor N) => L x) (tensor_raising_actual p)
  have hf := congrArg (fun L : TensorSpace N →ₗ[ℂ] State (Divisor N) => L y) (tensor_lowering_actual p)
  change tensorToDivisor (tensorRaising p x)=DivisorSpinNormalizationV1.raising p.val (tensorToDivisor x) at he
  change tensorToDivisor (tensorLowering p y)=DivisorSpinNormalizationV1.lowering p.val (tensorToDivisor y) at hf
  rw [he,hf]
  exact DivisorNormalizedAdjointV1.hermitian_adjoint (index_prime p) _ _

theorem tensor_weight_adjoint (p : PrimeIndex N) (x y : TensorSpace N) :
    tensorInner (tensorWeight p x) y=tensorInner x (tensorWeight p y) := by
  rw [← tensor_divisor_inner,← tensor_divisor_inner]
  have he := congrArg (fun L : TensorSpace N →ₗ[ℂ] State (Divisor N) => L x) (tensor_weight_actual p)
  have hf := congrArg (fun L : TensorSpace N →ₗ[ℂ] State (Divisor N) => L y) (tensor_weight_actual p)
  change tensorToDivisor (tensorWeight p x)=HasseWeightOperatorV1.weightOp p.val (tensorToDivisor x) at he
  change tensorToDivisor (tensorWeight p y)=HasseWeightOperatorV1.weightOp p.val (tensorToDivisor y) at hf
  rw [he,hf]
  exact HasseWeightOperatorV1.weight_self_adjoint p.val _ _

end
end FVLT.PrimeTensorRealizationV1
