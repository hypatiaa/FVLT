import FVLTDivisorNormalizedAdjointV1
import FVLTHasseMixedCommutationV1

/-! Distinct prime axes commute in the actual normalized weighted realization. -/
namespace FVLT.DivisorCrossPrimeSpinV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 HasseOperatorAlgebraV1
open HasseWeightOperatorV1 ArithmeticMovesV1 DivisorSpinNormalizationV1
noncomputable section
variable {N : ℕ} [NeZero N]

def exponentDiagonal (p : ℕ) (g : ℕ → ℂ) : State (Divisor N) →ₗ[ℂ] State (Divisor N) :=
  diagonal (fun d => g (d.val.factorization p))

omit [NeZero N] in
theorem diagonal_basis (p : ℕ) (g : ℕ → ℂ) (d : Divisor N) :
    exponentDiagonal p g (basis d)=g (d.val.factorization p) • basis d :=
  HasseWeightOperatorV1.diagonal_basis _ _

theorem diagonal_raise {p q : ℕ} (hq : q.Prime) (hpq : p≠q) (g : ℕ → ℂ) :
    Commute (exponentDiagonal (N:=N) p g) (raiseOp q) := by
  apply linear_eq_of_basis
  intro d
  change exponentDiagonal p g (raiseOp q (basis d))=raiseOp q (exponentDiagonal p g (basis d))
  rw [diagonal_basis,map_smul]
  by_cases h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) q
  · rw [raise_basis_actual hq d h,diagonal_basis]
    have he := congrFun (factorization_prime_step (NeZero.ne N) hq d
      (ArithmeticMovesV1.raise (NeZero.ne N) hq d h) rfl) p
    simp only [coordinates,ColoredMovesV1.rawRaise,hpq,↓reduceIte] at he
    rw [he]
  · have hb := mt (canRaise_iff_mul_dvd (NeZero.ne N) hq d).mpr h
    rw [raise_basis_blocked q d hb,map_zero]
    simp

theorem diagonal_lower {p q : ℕ} (hq : q.Prime) (hpq : p≠q) (g : ℕ → ℂ) :
    Commute (exponentDiagonal (N:=N) p g) (lowerOp q) := by
  apply linear_eq_of_basis
  intro d
  change exponentDiagonal p g (lowerOp q (basis d))=lowerOp q (exponentDiagonal p g (basis d))
  rw [diagonal_basis,map_smul]
  by_cases h : q ∣ d.val
  · rw [lower_basis hq d h,diagonal_basis]
    have he := congrFun (factorization_prime_step (NeZero.ne N) hq (ArithmeticMovesV1.lower d h)
      d (lower_mul_prime d h).symm) p
    simp only [coordinates,ColoredMovesV1.rawRaise,hpq,↓reduceIte] at he
    rw [he]
  · rw [lower_basis_blocked q d h,map_zero]
    simp

omit [NeZero N] in
theorem diagonals_commute (p q : ℕ) (g h : ℕ → ℂ) :
    Commute (exponentDiagonal (N:=N) p g) (exponentDiagonal q h) := by
  apply LinearMap.ext; intro x; funext d
  change g (d.val.factorization p)*(h (d.val.factorization q)*x d)=
    h (d.val.factorization q)*(g (d.val.factorization p)*x d)
  ring

theorem real_diagonal_adjoint (p : ℕ) (g : ℕ → ℝ) (x y : State (Divisor N)) :
    FiniteMatrixAdjointV1.inner (exponentDiagonal p (fun k => (g k:ℂ)) x) y=
      FiniteMatrixAdjointV1.inner x (exponentDiagonal p (fun k => (g k:ℂ)) y) := by
  apply Finset.sum_congr rfl
  intro d _
  simp only [exponentDiagonal,diagonal,LinearMap.coe_mk,AddHom.coe_mk,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

def edgeWeight (p : ℕ) (k : ℕ) : ℝ := Real.sqrt (SpinProductWeightsV1.edge (N.factorization p) k:ℝ)
def edgeDiagonal (p : ℕ) := exponentDiagonal (N:=N) p (fun k => (edgeWeight (N:=N) p k:ℂ))

theorem raising_factor {p : ℕ} (hp : p.Prime) :
    raising (N:=N) p=raiseOp p*edgeDiagonal p := by
  apply linear_eq_of_basis
  intro d
  change raising p (basis d)=raiseOp p (edgeDiagonal p (basis d))
  rw [edgeDiagonal,diagonal_basis,map_smul,DivisorNormalizedAdjointV1.raising_basis hp]
  rfl

theorem lowering_factor {p : ℕ} (hp : p.Prime) :
    lowering (N:=N) p=edgeDiagonal p*lowerOp p := by
  apply LinearMap.ext
  intro x
  apply inner_separates
  intro z
  have h := DivisorNormalizedAdjointV1.hermitian_adjoint hp z x
  rw [raising_factor hp] at h
  change FiniteMatrixAdjointV1.inner (raiseOp p (edgeDiagonal p z)) x=
    FiniteMatrixAdjointV1.inner z (lowering p x) at h
  rw [raise_lower_adjoint] at h
  rw [show edgeDiagonal p=exponentDiagonal p (fun k => (edgeWeight (N:=N) p k:ℂ)) from rfl,
    real_diagonal_adjoint] at h
  exact h.symm

theorem product_commute {M : Type*} [Semigroup M] {a b c d : M}
    (hac : Commute a c) (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d) :
    Commute (a*b) (c*d) := (hac.mul_right had).mul_left (hbc.mul_right hbd)

theorem raising_commute {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) :
    Commute (raising (N:=N) p) (raising q) := by
  rw [raising_factor hp,raising_factor hq]
  unfold edgeDiagonal
  exact product_commute (raises_commute (N:=N) p q)
    (diagonal_raise hp (Ne.symm hpq) _).symm (diagonal_raise hq hpq _)
    (diagonals_commute p q _ _)

theorem lowering_commute {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) :
    Commute (lowering (N:=N) p) (lowering q) := by
  rw [lowering_factor hp,lowering_factor hq]
  unfold edgeDiagonal
  exact product_commute (diagonals_commute p q _ _) (diagonal_lower hq hpq _)
    (diagonal_lower hp (Ne.symm hpq) _).symm (lowers_commute (N:=N) p q)

theorem mixed_commute {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) :
    Commute (raising (N:=N) p) (lowering q) := by
  rw [raising_factor hp,lowering_factor hq]
  unfold edgeDiagonal
  exact product_commute (diagonal_raise hp (Ne.symm hpq) _).symm
    (HasseMixedCommutationV1.mixed_commute hq hp (Ne.symm hpq))
    (diagonals_commute p q _ _) (diagonal_lower hq hpq _)

def weightFunction (p : ℕ) (k : ℕ) : ℂ := ((2*(k:ℤ)-(N.factorization p:ℤ):ℤ):ℂ)

omit [NeZero N] in
theorem weight_factor (p : ℕ) : weightOp (N:=N) p=exponentDiagonal p (weightFunction (N:=N) p) := rfl

omit [NeZero N] in
theorem weights_commute (p q : ℕ) : Commute (weightOp (N:=N) p) (weightOp q) := by
  rw [weight_factor,weight_factor]
  exact diagonals_commute p q _ _

theorem weight_raising_commute {p q : ℕ} (hq : q.Prime) (hpq : p≠q) :
    Commute (weightOp (N:=N) p) (raising q) := by
  rw [weight_factor,raising_factor hq]
  unfold edgeDiagonal
  exact (diagonal_raise (N:=N) hq hpq _).mul_right (diagonals_commute p q _ _)

theorem weight_lowering_commute {p q : ℕ} (hq : q.Prime) (hpq : p≠q) :
    Commute (weightOp (N:=N) p) (lowering q) := by
  rw [weight_factor,lowering_factor hq]
  unfold edgeDiagonal
  exact (diagonals_commute (N:=N) p q _ _).mul_right (diagonal_lower hq hpq _)

end
end FVLT.DivisorCrossPrimeSpinV1