import FVLTHasseBoundaryProjectorsV1

/-! The source's doubled exponent weight as an actual diagonal operator.
The ladder-weight relations do not assert the optional weighted sl2 commutator. -/
namespace FVLT.HasseWeightOperatorV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 HasseOperatorAlgebraV1
open ArithmeticMovesV1 HasseBoundaryProjectorsV1
noncomputable section

def diagonal {D : Type*} (w : D → ℂ) : State D →ₗ[ℂ] State D where
  toFun x d := w d*x d
  map_add' x y := by funext d; simp [mul_add]
  map_smul' c x := by
    funext d
    change w d*(c*x d)=c*(w d*x d)
    ring

theorem diagonal_basis {D : Type*} [DecidableEq D] (w : D → ℂ) (d : D) :
    diagonal w (basis d) = w d • basis d := by
  funext e
  by_cases he : e=d
  · subst e; simp [diagonal,basis]
  · simp [diagonal,basis,he]

variable {N : ℕ} [NeZero N]

def weightOp (p : ℕ) : State (Divisor N) →ₗ[ℂ] State (Divisor N) :=
  diagonal (fun d => (doubledWeight p d : ℂ))

omit [NeZero N] in
theorem weight_basis (p : ℕ) (d : Divisor N) :
    weightOp p (basis d) = (doubledWeight p d : ℂ) • basis d := diagonal_basis _ _

theorem weight_self_adjoint (p : ℕ) (x y : State (Divisor N)) :
    FiniteMatrixAdjointV1.inner (weightOp p x) y =
      FiniteMatrixAdjointV1.inner x (weightOp p y) := by
  apply Finset.sum_congr rfl
  intro d _
  simp only [weightOp,diagonal,LinearMap.coe_mk,AddHom.coe_mk,star_mul,star_intCast]
  ring

theorem weight_raise_commutator {p : ℕ} (hp : p.Prime) :
    weightOp (N := N) p * raiseOp p - raiseOp p * weightOp p = (2 : ℂ) • raiseOp p := by
  apply linear_eq_of_basis
  intro d
  change weightOp p (raiseOp p (basis d)) - raiseOp p (weightOp p (basis d)) =
    (2 : ℂ) • raiseOp p (basis d)
  rw [weight_basis,map_smul]
  by_cases h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p
  · rw [raise_basis_actual hp d h,weight_basis,weight_raise hp d h]
    push_cast
    module
  · have hb := mt (canRaise_iff_mul_dvd (NeZero.ne N) hp d).mpr h
    rw [raise_basis_blocked p d hb,map_zero]
    simp

theorem weight_lower_commutator {p : ℕ} (hp : p.Prime) :
    weightOp (N := N) p * lowerOp p - lowerOp p * weightOp p = (-2 : ℂ) • lowerOp p := by
  apply linear_eq_of_basis
  intro d
  change weightOp p (lowerOp p (basis d)) - lowerOp p (weightOp p (basis d)) =
    (-2 : ℂ) • lowerOp p (basis d)
  rw [weight_basis,map_smul]
  by_cases h : p ∣ d.val
  · rw [lower_basis hp d h,weight_basis,weight_lower hp d h]
    push_cast
    module
  · rw [lower_basis_blocked p d h,map_zero]
    simp

theorem unweighted_not_sl2 {p : ℕ} (hp : p.Prime) (ha : 2 ≤ N.factorization p) :
    raiseOp (N := N) p * lowerOp p - lowerOp p * raiseOp p ≠ weightOp p := by
  intro he
  let d : Divisor N := ⟨1,one_dvd N⟩
  have hpN : p ∣ N :=
    (hp.dvd_iff_one_le_factorization (NeZero.ne N)).mpr (by omega)
  have hd : d.val*p ∣ N := by simpa [d] using hpN
  have hn : ¬p ∣ d.val := by simpa [d] using hp.not_dvd_one
  have hb := congrArg (fun A : State (Divisor N) →ₗ[ℂ] State (Divisor N) => A (basis d)) he
  change raiseOp p (lowerOp p (basis d))-lowerOp p (raiseOp p (basis d)) = _ at hb
  rw [raise_lower_basis hp,lower_raise_basis hp,weight_basis] at hb
  simp only [ite_eq_right hn,ite_eq_left hd,zero_sub] at hb
  have hx := congrFun hb d
  have hc : (1 : ℂ) = (N.factorization p : ℂ) := by
    simpa [basis,d,doubledWeight] using congrArg Neg.neg hx
  have hcN : 1 = N.factorization p := by exact_mod_cast hc
  omega

end
end FVLT.HasseWeightOperatorV1
