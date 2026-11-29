import FVLTHasseWeightOperatorV1
import FVLTIntegralSpinStringV1

/-! Opus's integral coefficient convention realized on actual complex divisor states.
This is not the coefficient-free adjoint lowering operator. -/
namespace FVLT.DivisorIntegralSpinV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 HasseOperatorAlgebraV1
open ArithmeticMovesV1 HasseBoundaryProjectorsV1 HasseWeightOperatorV1
noncomputable section
variable {N : ℕ} [NeZero N]

def coefficient (p : ℕ) (d : Divisor N) : ℤ :=
  (d.val.factorization p:ℤ)*((N.factorization p:ℤ)-d.val.factorization p+1)

def weightedLower (p : ℕ) : State (Divisor N) →ₗ[ℂ] State (Divisor N) :=
  lowerOp p * diagonal (fun d => (coefficient p d:ℂ))

theorem weighted_lower_basis (p : ℕ) (d : Divisor N) :
    weightedLower p (basis d) = (coefficient p d:ℂ) • lowerOp p (basis d) := by
  change lowerOp p (diagonal _ (basis d)) = _
  rw [diagonal_basis,map_smul]

theorem weighted_lower_actual {p : ℕ} (hp : p.Prime) (d : Divisor N) (h : p ∣ d.val) :
    weightedLower p (basis d) = (coefficient p d:ℂ) • basis (ArithmeticMovesV1.lower d h) := by
  rw [weighted_lower_basis,lower_basis hp d h]

theorem weighted_lower_blocked (p : ℕ) (d : Divisor N) (h : ¬p ∣ d.val) :
    weightedLower p (basis d)=0 := by
  rw [weighted_lower_basis,lower_basis_blocked p d h]
  simp

theorem coefficient_nonneg (p : ℕ) (d : Divisor N) : 0≤coefficient p d := by
  have hb : d.val.factorization p≤N.factorization p := (encode (NeZero.ne N) d).property p
  have hi : (d.val.factorization p:ℤ)≤(N.factorization p:ℤ) := by exact_mod_cast hb
  unfold coefficient
  apply mul_nonneg
  · exact Int.natCast_nonneg _
  · omega

theorem coefficient_bottom {p : ℕ} (hp : p.Prime) (d : Divisor N) (h : ¬p ∣ d.val) :
    coefficient p d=0 := by
  have he : d.val.factorization p=0 := by
    have hn := mt (hp.dvd_iff_one_le_factorization (divisor_ne_zero (NeZero.ne N) d)).mpr h
    omega
  simp [coefficient,he]

theorem coefficient_raise {p : ℕ} (hp : p.Prime) (d : Divisor N)
    (h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p) :
    coefficient p (ArithmeticMovesV1.raise (NeZero.ne N) hp d h) =
      ((d.val.factorization p:ℤ)+1)*((N.factorization p:ℤ)-d.val.factorization p) := by
  have he := congrFun (factorization_prime_step (NeZero.ne N) hp d
    (ArithmeticMovesV1.raise (NeZero.ne N) hp d h) rfl) p
  simp only [coordinates,ColoredMovesV1.rawRaise,↓reduceIte] at he
  simp only [coefficient,he,Nat.cast_add,Nat.cast_one]
  ring

theorem raising_weighted_lower_basis {p : ℕ} (hp : p.Prime) (d : Divisor N) :
    raiseOp p (weightedLower p (basis d)) = (coefficient p d:ℂ) • basis d := by
  rw [weighted_lower_basis,map_smul,raise_lower_basis hp]
  split_ifs with h
  · rfl
  · rw [coefficient_bottom hp d h]
    simp

theorem weighted_lower_raising_basis {p : ℕ} (hp : p.Prime) (d : Divisor N) :
    weightedLower p (raiseOp p (basis d)) =
      ((((d.val.factorization p:ℤ)+1)*((N.factorization p:ℤ)-d.val.factorization p):ℤ):ℂ) • basis d := by
  by_cases h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p
  · rw [raise_basis_actual hp d h,weighted_lower_basis,coefficient_raise hp d h]
    have hh : lowerOp p (basis (ArithmeticMovesV1.raise (NeZero.ne N) hp d h))=basis d := by
      rw [← raise_basis_actual hp d h,lower_raise_basis hp]
      simp only [(canRaise_iff_mul_dvd (NeZero.ne N) hp d).mp h,↓reduceIte]
    rw [hh]
  · have hb := mt (canRaise_iff_mul_dvd (NeZero.ne N) hp d).mpr h
    have he : d.val.factorization p=N.factorization p := by
      have hc : d.val.factorization p≤N.factorization p := (encode (NeZero.ne N) d).property p
      change ¬d.val.factorization p<N.factorization p at h
      omega
    rw [raise_basis_blocked p d hb,map_zero,he]
    simp

theorem EF_commutator {p : ℕ} (hp : p.Prime) :
    raiseOp (N := N) p * weightedLower p-weightedLower p * raiseOp p=weightOp p := by
  apply linear_eq_of_basis
  intro d
  change raiseOp p (weightedLower p (basis d))-weightedLower p (raiseOp p (basis d)) = _
  rw [raising_weighted_lower_basis hp,weighted_lower_raising_basis hp,weight_basis]
  unfold coefficient doubledWeight
  push_cast
  module

theorem HF_commutator {p : ℕ} (hp : p.Prime) :
    weightOp (N := N) p * weightedLower p-weightedLower p * weightOp p =
      (-2:ℂ) • weightedLower p := by
  apply linear_eq_of_basis
  intro d
  change weightOp p (weightedLower p (basis d))-weightedLower p (weightOp p (basis d)) =
    (-2:ℂ) • weightedLower p (basis d)
  rw [weight_basis,map_smul,weighted_lower_basis,map_smul]
  by_cases h : p ∣ d.val
  · rw [lower_basis hp d h,weight_basis,weight_lower hp d h]
    push_cast
    module
  · rw [lower_basis_blocked p d h]
    simp

theorem HE_commutator {p : ℕ} (hp : p.Prime) :
    weightOp (N := N) p * raiseOp p-raiseOp p * weightOp p=(2:ℂ) • raiseOp p :=
  weight_raise_commutator hp

end
end FVLT.DivisorIntegralSpinV1
