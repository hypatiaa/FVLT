import FVLTHassePrimeOperatorsV1

/-! Linear extension from divisor basis and coefficient-free raising composition. -/
namespace FVLT.HasseOperatorAlgebraV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1
noncomputable section

theorem state_expansion {D : Type*} [Fintype D] [DecidableEq D] (x : State D) :
    x=∑ d, x d • basis d := by
  funext e
  simp [basis,Pi.single_apply]

theorem linear_eq_of_basis {D : Type*} [Fintype D] [DecidableEq D]
    (L M : State D →ₗ[ℂ] State D) (h : ∀ d, L (basis d)=M (basis d)) : L=M := by
  apply LinearMap.ext
  intro x
  rw [state_expansion x,map_sum,map_sum]
  simp only [map_smul]
  simp_rw [h]

theorem inner_separates {D : Type*} [Fintype D] [DecidableEq D] (x y : State D)
    (h : ∀ z, inner z x=inner z y) : x=y := by
  funext d
  have he := h (basis d)
  simpa [FiniteMatrixAdjointV1.inner,basis,Pi.single_apply] using he

variable {N : ℕ} [NeZero N]

theorem raise_multiply (p q : ℕ) : raiseOp (N := N) p*raiseOp q = raiseOp (q*p) := by
  apply linear_eq_of_basis
  intro d
  change raiseOp p (raiseOp q (basis d))=raiseOp (q*p) (basis d)
  by_cases h : (d.val*q)*p ∣ N
  · have hq : d.val*q ∣ N := dvd_trans (dvd_mul_right (d.val*q) p) h
    have hr : d.val*(q*p) ∣ N := by simpa [Nat.mul_assoc] using h
    rw [raise_basis q d hq,raise_basis p ⟨d.val*q,hq⟩ h,raise_basis (q*p) d hr]
    congr 1
    apply Divisor.ext
    exact Nat.mul_assoc _ _ _
  · have hr : ¬d.val*(q*p) ∣ N := by simpa [Nat.mul_assoc] using h
    rw [raise_basis_blocked (q*p) d hr]
    by_cases hq : d.val*q ∣ N
    · rw [raise_basis q d hq,raise_basis_blocked p ⟨d.val*q,hq⟩ h]
    · rw [raise_basis_blocked q d hq,map_zero]

theorem raises_commute (p q : ℕ) :
    raiseOp (N := N) p*raiseOp q = raiseOp q*raiseOp p := by
  rw [raise_multiply,raise_multiply,Nat.mul_comm p q]

theorem lowers_commute (p q : ℕ) :
    lowerOp (N := N) p*lowerOp q = lowerOp q*lowerOp p := by
  apply LinearMap.ext
  intro x
  apply inner_separates
  intro z
  change inner z (lowerOp p (lowerOp q x))=inner z (lowerOp q (lowerOp p x))
  rw [← raise_lower_adjoint,← raise_lower_adjoint,← raise_lower_adjoint,← raise_lower_adjoint]
  have he := congrArg (fun L : State (Divisor N) →ₗ[ℂ] State (Divisor N) => L z) (raises_commute p q)
  change raiseOp p (raiseOp q z)=raiseOp q (raiseOp p z) at he
  rw [he]

theorem raise_one : raiseOp (N := N) 1=1 := by
  apply linear_eq_of_basis
  intro d
  change raiseOp 1 (basis d)=basis d
  have hd : d.val*1 ∣ N := by simpa using d.dvd_atom
  rw [raise_basis 1 d hd]
  congr 1
  apply Divisor.ext
  exact Nat.mul_one _

end
end FVLT.HasseOperatorAlgebraV1
