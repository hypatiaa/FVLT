import FVLTDivisorCrossPrimeSpinV1
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.OfAssociative

/-! Standard Mathlib sl2 triples and primitive highest vectors in the actual
normalized divisor endomorphism algebra. Nonzero factors require p dividing N. -/
namespace FVLT.DivisorSl2TripleV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 HasseWeightOperatorV1
open DivisorSpinNormalizationV1 DivisorNormalizedAdjointV1 ArithmeticMovesV1
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N]

def lowest : Divisor N := ⟨1,one_dvd N⟩
def highest : Divisor N := ⟨N,dvd_rfl⟩

omit [NeZero N] in
theorem basis_ne_zero (d : Divisor N) : basis d≠0 := by
  intro hz
  have h := congrFun hz d
  simp [basis] at h

theorem weight_ne_zero {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) : weightOp (N:=N) p≠0 := by
  intro hz
  have hh := congrArg (fun A : State (Divisor N) →ₗ[ℂ] State (Divisor N) => A (basis lowest) lowest) hz
  change weightOp p (basis lowest) lowest=0 at hh
  rw [weight_basis] at hh
  have hc : -(N.factorization p:ℂ)=0 := by
    simpa [basis,doubledWeight,lowest] using hh
  have hn : N.factorization p=0 := by exact_mod_cast (neg_eq_zero.mp hc)
  have hpN := (hp.dvd_iff_one_le_factorization (NeZero.ne N)).mp hdiv
  omega

theorem standardTriple {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) :
    IsSl2Triple (weightOp (N:=N) p) (raising p) (lowering p) where
  h_ne_zero := weight_ne_zero hp hdiv
  lie_e_f := by
    change raising p*lowering p-lowering p*raising p=weightOp p
    exact DivisorSpinNormalizationV1.EF_commutator hp
  lie_h_e_nsmul := by
    change weightOp p*raising p-raising p*weightOp p=2 • raising p
    rw [DivisorSpinNormalizationV1.HE_commutator hp]
    simp [two_smul]
  lie_h_f_nsmul := by
    change weightOp p*lowering p-lowering p*weightOp p=-(2 • lowering p)
    rw [DivisorSpinNormalizationV1.HF_commutator hp]
    change (-(2:ℂ)) • lowering p = -((2:ℕ) • lowering p)
    exact (neg_smul (2:ℂ) (lowering (N:=N) p)).trans (congrArg Neg.neg (by simp [two_smul]))

omit [NeZero N] in
theorem highest_weight (p : ℕ) : weightOp p (basis (highest (N:=N)))=
    (N.factorization p:ℂ) • basis highest := by
  rw [weight_basis]
  have hw : doubledWeight p (highest (N:=N))=(N.factorization p:ℤ) := by
    unfold doubledWeight highest
    ring
  rw [hw]
  push_cast
  rfl

omit [NeZero N] in
theorem lowest_weight (p : ℕ) : weightOp p (basis (lowest (N:=N)))=
    -(N.factorization p:ℂ) • basis lowest := by
  rw [weight_basis]
  simp [doubledWeight,lowest]

theorem highest_raising_zero {p : ℕ} (hp : p.Prime) : raising p (basis (highest (N:=N)))=0 := by
  have hn : ¬(highest (N:=N)).val*p ∣ N := by
    intro h
    have hc := (canRaise_iff_mul_dvd (NeZero.ne N) hp (highest (N:=N))).mpr h
    change N.factorization p<N.factorization p at hc
    omega
  exact raising_blocked p highest hn

theorem lowest_lowering_zero {p : ℕ} (hp : p.Prime) : lowering p (basis (lowest (N:=N)))=0 := by
  apply lowering_blocked
  simpa [lowest] using hp.not_dvd_one

theorem highest_primitive {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) :
    (standardTriple hp hdiv).HasPrimitiveVectorWith (basis (highest (N:=N))) (N.factorization p:ℂ) where
  ne_zero := basis_ne_zero highest
  lie_h := by
    change weightOp p (basis highest)=(N.factorization p:ℂ) • basis highest
    exact highest_weight p
  lie_e := by
    change raising p (basis highest)=0
    exact highest_raising_zero hp

end
end FVLT.DivisorSl2TripleV1
