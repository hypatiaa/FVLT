import FVLTDivisorSl2TripleV1

/-! Native primitive-vector ladder results applied to actual divisor operators. -/
namespace FVLT.DivisorHighestLadderV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 HasseWeightOperatorV1
open DivisorSpinNormalizationV1 DivisorNormalizedAdjointV1 DivisorSl2TripleV1 ArithmeticMovesV1
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N]

def descend (p n : ℕ) : State (Divisor N) := ((lowering p)^n) (basis highest)

theorem descend_zero (p : ℕ) : descend (N:=N) p 0=basis highest := by simp [descend]

theorem descend_succ (p n : ℕ) : descend (N:=N) p (n+1)=lowering p (descend p n) := by
  unfold descend
  rw [pow_succ']
  rfl

theorem weight_descend {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) (n : ℕ) :
    weightOp p (descend (N:=N) p n)=((N.factorization p:ℂ)-2*(n:ℂ)) • descend p n := by
  have h := (highest_primitive hp hdiv).lie_h_pow_toEnd_f n
  simp only [LieModule.toEnd_module_end,LieHom.id_apply,Module.End.lie_apply] at h
  change weightOp p (descend p n)=((N.factorization p:ℂ)-2*(n:ℂ)) • descend p n at h
  exact h

theorem raise_descend_succ {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) (n : ℕ) :
    raising p (descend (N:=N) p (n+1))=
      (((n:ℂ)+1)*((N.factorization p:ℂ)-(n:ℂ))) • descend p n := by
  have h := (highest_primitive hp hdiv).lie_e_pow_succ_toEnd_f n
  simp only [LieModule.toEnd_module_end,LieHom.id_apply,Module.End.lie_apply] at h
  change raising p (descend p (n+1))=(((n:ℂ)+1)*((N.factorization p:ℂ)-(n:ℂ))) • descend p n at h
  exact h

theorem descend_ne_zero {p n : ℕ} (hp : p.Prime) (hdiv : p ∣ N) (hn : n≤N.factorization p) :
    descend (N:=N) p n≠0 := by
  have h := (highest_primitive hp hdiv).pow_toEnd_f_ne_zero_of_eq_nat
    (n:=N.factorization p) rfl hn
  simp only [LieModule.toEnd_module_end,LieHom.id_apply] at h
  change descend p n≠0 at h
  exact h

theorem descend_cap_succ_zero {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) :
    descend (N:=N) p (N.factorization p+1)=0 := by
  have h := (highest_primitive hp hdiv).pow_toEnd_f_eq_zero_of_eq_nat
    (n:=N.factorization p) rfl
  simp only [LieModule.toEnd_module_end,LieHom.id_apply] at h
  change descend p (N.factorization p+1)=0 at h
  exact h

theorem descend_zero_of_gt {p n : ℕ} (hp : p.Prime) (hdiv : p ∣ N) (hn : N.factorization p<n) :
    descend (N:=N) p n=0 := by
  let t := n-(N.factorization p+1)
  have he : n=t+(N.factorization p+1) := by dsimp [t]; omega
  rw [he]
  unfold descend
  rw [pow_add]
  change ((lowering p)^t) (descend p (N.factorization p+1))=0
  rw [descend_cap_succ_zero hp hdiv,map_zero]

theorem descend_zero_iff {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) (n : ℕ) :
    descend (N:=N) p n=0 ↔ N.factorization p<n := by
  constructor
  · intro hz
    by_contra hn
    exact descend_ne_zero hp hdiv (Nat.le_of_not_gt hn) hz
  · exact descend_zero_of_gt hp hdiv

theorem first_descent {p : ℕ} (hp : p.Prime) (hdiv : p ∣ N) :
    descend (N:=N) p 1=(Real.sqrt (N.factorization p:ℝ):ℂ) •
      basis (ArithmeticMovesV1.lower (highest (N:=N)) hdiv) := by
  unfold descend
  rw [pow_one,lowering_actual hp highest hdiv]
  have he := congrFun (factorization_prime_step (NeZero.ne N) hp
    (ArithmeticMovesV1.lower (highest (N:=N)) hdiv) highest (lower_mul_prime highest hdiv).symm) p
  simp only [coordinates,ColoredMovesV1.rawRaise,↓reduceIte] at he
  change N.factorization p=(ArithmeticMovesV1.lower (highest (N:=N)) hdiv).val.factorization p+1 at he
  have hs : N.factorization p-(ArithmeticMovesV1.lower (highest (N:=N)) hdiv).val.factorization p=1 := by omega
  have hc : SpinProductWeightsV1.edge (N.factorization p)
      ((ArithmeticMovesV1.lower (highest (N:=N)) hdiv).val.factorization p)=N.factorization p := by
    unfold SpinProductWeightsV1.edge
    rw [hs,mul_one]
    exact he.symm
  unfold edgeCoefficient
  rw [hc]

end
end FVLT.DivisorHighestLadderV1
