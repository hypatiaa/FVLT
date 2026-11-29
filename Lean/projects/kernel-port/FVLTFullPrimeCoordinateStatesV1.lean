import FVLTDivisorStringIntertwinersV1
import FVLTFinitePrimeProductV1

/-! Whole-state reindexing to the finite product of prime exponent coordinates.
Box functions are explicit here; no TensorProduct object is silently identified. -/
namespace FVLT.FullPrimeCoordinateStatesV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 FinitePrimeProductV1
open HassePrimeOperatorsV1 HasseWeightOperatorV1
noncomputable section
variable {N : ℕ} [NeZero N]

abbrev BoxState (N : ℕ) := Box N → ℂ

def coordinateEquiv : Divisor N ≃ Box N := (divisorBoxIso (NeZero.ne N)).toEquiv

def stateEquiv : State (Divisor N) ≃ₗ[ℂ] BoxState N where
  toFun x b := x (coordinateEquiv.symm b)
  invFun y d := y (coordinateEquiv d)
  left_inv x := by funext d; simp
  right_inv y := by funext b; simp
  map_add' x y := rfl
  map_smul' c x := rfl

theorem state_apply (x : State (Divisor N)) (b : Box N) :
    stateEquiv x b=x (coordinateEquiv.symm b) := rfl
theorem state_inverse_apply (x : BoxState N) (d : Divisor N) :
    stateEquiv.symm x d=x (coordinateEquiv d) := rfl

theorem inverse_exponent (b : Box N) (p : PrimeIndex N) :
    (coordinateEquiv.symm b).val.factorization p.val=(b p).val := by
  have h := divisor_box_coordinate (NeZero.ne N) (coordinateEquiv.symm b) p
  change (coordinateEquiv (coordinateEquiv.symm b) p).val=_ at h
  simpa using h.symm

theorem state_basis (d : Divisor N) : stateEquiv (basis d)=basis (coordinateEquiv d) := by
  funext b
  have he : coordinateEquiv.symm b=d ↔ b=coordinateEquiv d := by
    constructor
    · intro h; rw [← h,Equiv.apply_symm_apply]
    · intro h; rw [h,Equiv.symm_apply_apply]
  simp [stateEquiv,basis,Pi.single_apply,he]

theorem state_inner (x y : State (Divisor N)) :
    FiniteMatrixAdjointV1.inner (stateEquiv x) (stateEquiv y)=FiniteMatrixAdjointV1.inner x y := by
  change (∑ b : Box N, star (x (coordinateEquiv.symm b))*y (coordinateEquiv.symm b))=_
  exact Equiv.sum_comp coordinateEquiv.symm (fun d => star (x d)*y d)

theorem state_normSq (x : State (Divisor N)) : normSq (stateEquiv x)=normSq x := by
  change (∑ b : Box N, Complex.normSq (x (coordinateEquiv.symm b)))=_
  exact Equiv.sum_comp coordinateEquiv.symm (fun d => Complex.normSq (x d))

def coordinateWeight (p : PrimeIndex N) : BoxState N →ₗ[ℂ] BoxState N :=
  diagonal (fun b => ((2*((b p).val:ℤ)-(N.factorization p.val:ℤ):ℤ):ℂ))

theorem weight_intertwines (p : PrimeIndex N) :
    stateEquiv.toLinearMap ∘ₗ weightOp p.val=coordinateWeight p ∘ₗ stateEquiv.toLinearMap := by
  apply LinearMap.ext
  intro x
  funext b
  change (doubledWeight p.val (coordinateEquiv.symm b):ℂ)*x (coordinateEquiv.symm b)=_
  unfold doubledWeight
  rw [inverse_exponent]
  rfl

def productState (f : (p : PrimeIndex N) → Fin (N.factorization p.val+1) → ℂ) : BoxState N :=
  fun b => ∏ p, f p (b p)

omit [NeZero N] in
theorem product_basis (b0 : Box N) : productState (fun p => basis (b0 p))=basis b0 := by
  classical
  funext b
  by_cases h : b=b0
  · subst b
    simp [productState,basis]
    exact Finset.prod_const_one
  · have he : ∃ p, b p≠b0 p := by
      by_contra! he
      exact h (funext he)
    obtain ⟨p,hp⟩ := he
    have hz : (∏ r : PrimeIndex N, basis (b0 r) (b r))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ p)
      simp [basis,hp]
    change (∏ r : PrimeIndex N, basis (b0 r) (b r))=basis b0 b
    rw [hz]
    simp [basis,h]

theorem state_basis_product (d : Divisor N) :
    stateEquiv (basis d)=productState (fun p => basis (coordinateEquiv d p)) := by
  rw [state_basis,product_basis]

theorem whole_state_dimension : Module.finrank ℂ (State (Divisor N))=
    ∏ p : PrimeIndex N, (N.factorization p.val+1) := by
  calc
    _ = Fintype.card (Divisor N) := by simp [State]
    _ = _ := divisor_count

end
end FVLT.FullPrimeCoordinateStatesV1
