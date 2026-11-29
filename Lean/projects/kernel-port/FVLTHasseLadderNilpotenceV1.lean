import FVLTHasseOperatorAlgebraV1

/-! Finite coefficient-free prime ladder powers and cap-plus-one nilpotence. -/
namespace FVLT.HasseLadderNilpotenceV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 HasseOperatorAlgebraV1
noncomputable section
variable {N : ℕ} [NeZero N]

theorem raise_power (p k : ℕ) : (raiseOp (N := N) p)^k=raiseOp (p^k) := by
  induction k with
  | zero => simpa using (raise_one (N := N)).symm
  | succ k ih => rw [pow_succ,ih,raise_multiply,pow_succ']

theorem raise_zero_of_not_dvd (r : ℕ) (hr : ¬r∣N) : raiseOp (N := N) r=0 := by
  apply linear_eq_of_basis
  intro d
  have hd : ¬d.val*r ∣ N := fun h => hr (dvd_trans (dvd_mul_left r d.val) h)
  simpa only [LinearMap.zero_apply] using raise_basis_blocked r d hd

theorem raising_nilpotent {p : ℕ} (hp : p.Prime) :
    (raiseOp (N := N) p)^(N.factorization p+1)=0 := by
  rw [raise_power]
  apply raise_zero_of_not_dvd
  intro h
  have hb := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (NeZero.ne N)).mpr h p
  simp [Nat.factorization_pow,hp.factorization] at hb

theorem power_adjoint (p k : ℕ) (x y : State (Divisor N)) :
    FiniteMatrixAdjointV1.inner (((raiseOp p)^k) x) y=
      FiniteMatrixAdjointV1.inner x (((lowerOp p)^k) y) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ]
    change FiniteMatrixAdjointV1.inner (raiseOp p (((raiseOp p)^k) x)) y=
      FiniteMatrixAdjointV1.inner x (((lowerOp p)^k) (lowerOp p y))
    rw [raise_lower_adjoint,ih]

theorem lowering_nilpotent {p : ℕ} (hp : p.Prime) :
    (lowerOp (N := N) p)^(N.factorization p+1)=0 := by
  apply LinearMap.ext
  intro x
  apply inner_separates
  intro z
  have he := power_adjoint p (N.factorization p+1) z x
  rw [raising_nilpotent hp] at he
  simpa [FiniteMatrixAdjointV1.inner] using he.symm

end
end FVLT.HasseLadderNilpotenceV1
