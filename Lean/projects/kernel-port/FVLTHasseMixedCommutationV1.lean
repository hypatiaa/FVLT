import FVLTHasseLadderNilpotenceV1
import FVLTArithmeticPartialMovesV1

/-! Linear lift of actual partial arithmetic moves, including mixed distinct-prime commutation. -/
namespace FVLT.HasseMixedCommutationV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 HasseOperatorAlgebraV1
open ArithmeticMovesV1 ArithmeticPartialMovesV1 CoordinateEquivalenceV1
noncomputable section

def optionBasis {D : Type*} [DecidableEq D] (o : Option D) : State D := o.elim 0 basis

theorem linear_option_basis {D : Type*} [DecidableEq D] (L : State D →ₗ[ℂ] State D)
    (u : D → Option D) (h : ∀ d, L (basis d)=optionBasis (u d)) (o : Option D) :
    L (optionBasis o)=optionBasis (o.bind u) := by
  cases o with
  | none => simp [optionBasis]
  | some d => simpa [optionBasis] using h d

variable {N : ℕ} [NeZero N]

theorem raise_option {p : ℕ} (hp : p.Prime) (d : Divisor N) :
    raiseOp p (basis d)=optionBasis (up (NeZero.ne N) p d) := by
  by_cases h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p
  · rw [up_eq_arithmetic_raise (NeZero.ne N) hp d h,raise_basis_actual hp d h]
    rfl
  · have hb : ¬d.val*p ∣ N := mt (canRaise_iff_mul_dvd (NeZero.ne N) hp d).mpr h
    rw [raise_basis_blocked p d hb]
    have hu : up (NeZero.ne N) p d=none := by
      unfold up transport
      change (ColoredMovesV1.raise? (coordinates (NeZero.ne N) d) p).map _=none
      unfold ColoredMovesV1.CanRaise at h
      simp [ColoredMovesV1.raise?,h]
    rw [hu]
    rfl

theorem lower_option {p : ℕ} (hp : p.Prime) (d : Divisor N) :
    lowerOp p (basis d)=optionBasis (down (NeZero.ne N) p d) := by
  by_cases h : p∣d.val
  · rw [down_eq_arithmetic_lower (NeZero.ne N) hp d h,lower_basis hp d h]
    rfl
  · rw [lower_basis_blocked p d h]
    have hc : ¬ColoredMovesV1.CanLower (coordinates (NeZero.ne N) d) p := by
      intro hc
      apply h
      apply (hp.dvd_iff_one_le_factorization (divisor_ne_zero (NeZero.ne N) d)).mpr
      exact hc
    have hd : down (NeZero.ne N) p d=none := by
      unfold down transport
      change (ColoredMovesV1.lower? (coordinates (NeZero.ne N) d) p).map _=none
      unfold ColoredMovesV1.CanLower at hc
      have hv : (coordinates (NeZero.ne N) d).value p=0 := by omega
      simp [ColoredMovesV1.lower?,hv]
    rw [hd]
    rfl

theorem mixed_commute {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) :
    raiseOp (N := N) q*lowerOp p=lowerOp p*raiseOp q := by
  apply linear_eq_of_basis
  intro d
  change raiseOp q (lowerOp p (basis d))=lowerOp p (raiseOp q (basis d))
  rw [lower_option hp d,raise_option hq d,
    linear_option_basis (raiseOp q) (up (NeZero.ne N) q) (raise_option hq),
    linear_option_basis (lowerOp p) (down (NeZero.ne N) p) (lower_option hp)]
  exact congrArg optionBasis (down_up_commute (NeZero.ne N) hpq d)

end
end FVLT.HasseMixedCommutationV1
