import FVLTHasseLadderNilpotenceV1

/-! Exact zero-power criteria and minimal prime nilpotence index on the full divisor state space. -/
namespace FVLT.HasseSharpNilpotenceV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 HasseOperatorAlgebraV1
open HasseLadderNilpotenceV1
noncomputable section
variable {N : ℕ} [NeZero N]

theorem raise_zero_iff (r : ℕ) : raiseOp (N := N) r=0 ↔ ¬r∣N := by
  constructor
  · intro hz hr
    let oneDiv : Divisor N := ⟨1,one_dvd N⟩
    have hd : oneDiv.val*r ∣ N := by simpa [oneDiv] using hr
    have he := raise_basis r oneDiv hd
    rw [hz] at he
    have hh := congrFun he (⟨r,hr⟩ : Divisor N)
    simp [basis,oneDiv] at hh
  · exact raise_zero_of_not_dvd r

theorem raising_power_zero_iff {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (raiseOp (N := N) p)^k=0 ↔ N.factorization p<k := by
  rw [raise_power,raise_zero_iff,hp.pow_dvd_iff_le_factorization (NeZero.ne N),not_le]

theorem inner_swap {D : Type*} [Fintype D] (x y : State D) :
    star (FiniteMatrixAdjointV1.inner x y)=FiniteMatrixAdjointV1.inner y x := by
  simp only [FiniteMatrixAdjointV1.inner,star_sum,star_mul,star_star]

theorem powers_zero_iff (p k : ℕ) :
    (raiseOp (N := N) p)^k=0 ↔ (lowerOp (N := N) p)^k=0 := by
  constructor
  · intro hz
    apply LinearMap.ext
    intro x
    apply inner_separates
    intro z
    have he := power_adjoint p k z x
    rw [hz] at he
    simpa [FiniteMatrixAdjointV1.inner] using he.symm
  · intro hz
    apply LinearMap.ext
    intro x
    apply inner_separates
    intro z
    have he : FiniteMatrixAdjointV1.inner (((raiseOp p)^k) x) z=0 := by
      have h := power_adjoint p k x z
      rw [hz] at h
      simpa [FiniteMatrixAdjointV1.inner] using h
    have hs := congrArg star he
    rw [inner_swap] at hs
    simpa [FiniteMatrixAdjointV1.inner] using hs

theorem lowering_power_zero_iff {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (lowerOp (N := N) p)^k=0 ↔ N.factorization p<k := by
  rw [← powers_zero_iff,raising_power_zero_iff hp]

theorem least_raising_nilpotence {p : ℕ} (hp : p.Prime) :
    IsLeast {k : ℕ | 0<k ∧ (raiseOp (N := N) p)^k=0} (N.factorization p+1) := by
  constructor
  · exact ⟨by omega,(raising_power_zero_iff hp _).mpr (by omega)⟩
  · intro k hk
    have h := (raising_power_zero_iff hp k).mp hk.2
    omega

theorem least_lowering_nilpotence {p : ℕ} (hp : p.Prime) :
    IsLeast {k : ℕ | 0<k ∧ (lowerOp (N := N) p)^k=0} (N.factorization p+1) := by
  constructor
  · exact ⟨by omega,(lowering_power_zero_iff hp _).mpr (by omega)⟩
  · intro k hk
    have h := (lowering_power_zero_iff hp k).mp hk.2
    omega

theorem raising_basis_string (p k : ℕ) (d : Divisor N) :
    (((raiseOp p)^k) (basis d)) =
      if h : d.val*p^k ∣ N then basis (⟨d.val*p^k,h⟩ : Divisor N) else 0 := by
  rw [raise_power]
  split_ifs with h
  · exact raise_basis (p^k) d h
  · exact raise_basis_blocked (p^k) d h

end
end FVLT.HasseSharpNilpotenceV1
