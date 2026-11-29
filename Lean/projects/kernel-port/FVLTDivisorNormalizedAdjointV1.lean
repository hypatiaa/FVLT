import FVLTDivisorSpinNormalizationV1

/-! Explicit normalized arithmetic basis moves and their actual Hermitian adjoint. -/
namespace FVLT.DivisorNormalizedAdjointV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 HasseOperatorAlgebraV1
open ArithmeticMovesV1 DivisorSpinNormalizationV1 SpinProductWeightsV1
noncomputable section
variable {N : ℕ} [NeZero N]

def edgeCoefficient (p : ℕ) (d : Divisor N) : ℝ :=
  Real.sqrt (edge (N.factorization p) (d.val.factorization p):ℝ)

theorem raising_actual {p : ℕ} (hp : p.Prime) (d : Divisor N)
    (h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p) :
    raising p (basis d)=(edgeCoefficient p d:ℂ) •
      basis (ArithmeticMovesV1.raise (NeZero.ne N) hp d h) := by
  change normalization p (raiseOp p ((normalization p).symm (basis d))) = _
  rw [inverse_basis,map_smul,raise_basis_actual hp d h,map_smul,normalization_basis,smul_smul]
  have he := congrFun (factorization_prime_step (NeZero.ne N) hp d
    (ArithmeticMovesV1.raise (NeZero.ne N) hp d h) rfl) p
  simp only [coordinates,ColoredMovesV1.rawRaise,↓reduceIte] at he
  have hc : scale p (ArithmeticMovesV1.raise (NeZero.ne N) hp d h)/scale p d=edgeCoefficient p d := by
    unfold scale edgeCoefficient
    rw [he]
    exact SpinSqrtNormalizationV1.raising_ratio h
  have hz : (scale p (ArithmeticMovesV1.raise (NeZero.ne N) hp d h):ℂ)/(scale p d:ℂ)=
      (edgeCoefficient p d:ℂ) := by exact_mod_cast hc
  apply congrArg (fun c : ℂ => c • basis (ArithmeticMovesV1.raise (NeZero.ne N) hp d h))
  rw [div_eq_mul_inv] at hz
  simpa only [mul_comm] using hz

theorem raising_blocked (p : ℕ) (d : Divisor N) (h : ¬d.val*p ∣ N) :
    raising p (basis d)=0 := by
  change normalization p (raiseOp p ((normalization p).symm (basis d))) = _
  rw [inverse_basis,map_smul,raise_basis_blocked p d h]
  simp

theorem raising_basis {p : ℕ} (hp : p.Prime) (d : Divisor N) :
    raising p (basis d)=(edgeCoefficient p d:ℂ) • raiseOp p (basis d) := by
  by_cases h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p
  · rw [raising_actual hp d h,raise_basis_actual hp d h]
  · have hb := mt (canRaise_iff_mul_dvd (NeZero.ne N) hp d).mpr h
    rw [raising_blocked p d hb,raise_basis_blocked p d hb]
    simp

theorem lowering_actual {p : ℕ} (hp : p.Prime) (d : Divisor N) (h : p ∣ d.val) :
    lowering p (basis d)=(edgeCoefficient p (ArithmeticMovesV1.lower d h):ℂ) •
      basis (ArithmeticMovesV1.lower d h) := by
  change normalization p (DivisorIntegralSpinV1.weightedLower p ((normalization p).symm (basis d))) = _
  rw [inverse_basis,map_smul,DivisorIntegralSpinV1.weighted_lower_actual hp d h]
  simp only [map_smul,normalization_basis,smul_smul]
  have he := congrFun (factorization_prime_step (NeZero.ne N) hp (ArithmeticMovesV1.lower d h)
    d (lower_mul_prime d h).symm) p
  simp only [coordinates,ColoredMovesV1.rawRaise,↓reduceIte] at he
  have hb : d.val.factorization p≤N.factorization p := (encode (NeZero.ne N) d).property p
  have ht : (ArithmeticMovesV1.lower d h).val.factorization p<N.factorization p := by omega
  have hc : (DivisorIntegralSpinV1.coefficient p d:ℝ)=
      (edge (N.factorization p) ((ArithmeticMovesV1.lower d h).val.factorization p):ℝ) := by
    unfold DivisorIntegralSpinV1.coefficient edge
    rw [he,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (Nat.le_of_lt ht)]
    push_cast
    ring
  have hr : (DivisorIntegralSpinV1.coefficient p d:ℝ)*scale p (ArithmeticMovesV1.lower d h)/scale p d =
      edgeCoefficient p (ArithmeticMovesV1.lower d h) := by
    rw [hc]
    unfold scale edgeCoefficient
    rw [he]
    exact SpinSqrtNormalizationV1.lowering_ratio ht
  have hz : (DivisorIntegralSpinV1.coefficient p d:ℂ)*(scale p (ArithmeticMovesV1.lower d h):ℂ)/(scale p d:ℂ) =
      (edgeCoefficient p (ArithmeticMovesV1.lower d h):ℂ) := by exact_mod_cast hr
  apply congrArg (fun c : ℂ => c • basis (ArithmeticMovesV1.lower d h))
  rw [div_eq_mul_inv] at hz
  calc
    _ = (DivisorIntegralSpinV1.coefficient p d:ℂ)*(scale p (ArithmeticMovesV1.lower d h):ℂ)*(scale p d:ℂ)⁻¹ := by ring
    _ = _ := hz

theorem lowering_blocked (p : ℕ) (d : Divisor N) (h : ¬p ∣ d.val) :
    lowering p (basis d)=0 := by
  change normalization p (DivisorIntegralSpinV1.weightedLower p ((normalization p).symm (basis d))) = _
  rw [inverse_basis,map_smul,DivisorIntegralSpinV1.weighted_lower_blocked p d h]
  simp

def raisingMatrix (p : ℕ) : Matrix (Divisor N) (Divisor N) ℂ :=
  fun d e => if d.val=e.val*p then (edgeCoefficient p e:ℂ) else 0

theorem matrix_basis (p : ℕ) (e : Divisor N) :
    action (raisingMatrix p) (basis e)=(edgeCoefficient p e:ℂ) • raiseOp p (basis e) := by
  funext d
  rw [action_basis]
  change (if d.val=e.val*p then (edgeCoefficient p e:ℂ) else 0)=
    (edgeCoefficient p e:ℂ)*raiseOp p (basis e) d
  rw [raiseOp,action_basis]
  unfold HassePrimeOperatorsV1.raisingMatrix
  split_ifs <;> simp

theorem raising_eq_action {p : ℕ} (hp : p.Prime) :
    raising (N:=N) p=action (raisingMatrix p) := by
  apply linear_eq_of_basis
  intro d
  rw [raising_basis hp,matrix_basis]

theorem lowering_eq_action {p : ℕ} (hp : p.Prime) :
    lowering (N:=N) p=action (raisingMatrix p).conjTranspose := by
  apply linear_eq_of_basis
  intro e
  by_cases h : p ∣ e.val
  · rw [lowering_actual hp e h]
    funext d
    rw [action_basis]
    have he : e.val=d.val*p ↔ d=ArithmeticMovesV1.lower e h := by
      constructor
      · intro he
        apply Divisor.ext
        change d.val=e.val/p
        rw [he,Nat.mul_div_left _ hp.pos]
      · rintro rfl
        exact (lower_mul_prime e h).symm
    by_cases hd : d=ArithmeticMovesV1.lower e h
    · subst d
      simp [raisingMatrix,Matrix.conjTranspose_apply,he,basis]
    · have hn : ¬e.val=d.val*p := mt he.mp hd
      simp [raisingMatrix,Matrix.conjTranspose_apply,hn,basis,hd]
  · rw [lowering_blocked p e h]
    funext d
    rw [action_basis]
    have hn : ¬e.val=d.val*p := by
      intro he
      apply h
      rw [he]
      exact dvd_mul_left p d.val
    simp [raisingMatrix,Matrix.conjTranspose_apply,hn]

theorem hermitian_adjoint {p : ℕ} (hp : p.Prime) (x y : State (Divisor N)) :
    FiniteMatrixAdjointV1.inner (raising p x) y=FiniteMatrixAdjointV1.inner x (lowering p y) := by
  rw [raising_eq_action hp,lowering_eq_action hp]
  exact action_adjoint _ x y

end
end FVLT.DivisorNormalizedAdjointV1
