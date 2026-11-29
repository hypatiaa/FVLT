import FVLTHasseSharpNilpotenceV1

/-! Derived boundary projectors for the source's coefficient-free finite prime strings.
These are not the optional weighted sl2 operators. -/
namespace FVLT.HasseBoundaryProjectorsV1
open DivisorAtlasV1 FiniteMatrixAdjointV1 HassePrimeOperatorsV1 HasseOperatorAlgebraV1
open ArithmeticMovesV1
noncomputable section

def mask {D : Type*} (P : D → Prop) [DecidablePred P] : State D →ₗ[ℂ] State D where
  toFun x d := if P d then x d else 0
  map_add' x y := by funext d; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by funext d; simp only [Pi.smul_apply]; split_ifs <;> simp

theorem mask_basis {D : Type*} [DecidableEq D] (P : D → Prop) [DecidablePred P]
    (d : D) : mask P (basis d) = if P d then basis d else 0 := by
  funext e
  by_cases h : P d
  · by_cases he : e=d
    · subst e; simp [mask,h]
    · simp [mask,basis,he,h]
  · by_cases he : e=d
    · subst e; simp [mask,h]
    · simp [mask,basis,he,h]

theorem mask_idempotent {D : Type*} (P : D → Prop) [DecidablePred P] :
    mask P * mask P = mask P := by
  apply LinearMap.ext; intro x; funext d
  change (if P d then (if P d then x d else 0) else 0) = _
  by_cases h : P d <;> simp [mask,h]

theorem mask_self_adjoint {D : Type*} [Fintype D] (P : D → Prop) [DecidablePred P]
    (x y : State D) :
    FiniteMatrixAdjointV1.inner (mask P x) y = FiniteMatrixAdjointV1.inner x (mask P y) := by
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : P d <;> simp [mask,h]

variable {N : ℕ} [NeZero N]

def bottom (p : ℕ) : State (Divisor N) →ₗ[ℂ] State (Divisor N) :=
  mask (fun d => ¬p ∣ d.val)
def top (p : ℕ) : State (Divisor N) →ₗ[ℂ] State (Divisor N) :=
  mask (fun d => ¬d.val*p ∣ N)

theorem lower_raise_basis {p : ℕ} (hp : p.Prime) (d : Divisor N) :
    lowerOp p (raiseOp p (basis d)) = if d.val*p ∣ N then basis d else 0 := by
  split_ifs with h
  · rw [raise_basis p d h,lower_basis hp _ (dvd_mul_left p d.val)]
    congr 1
    apply Divisor.ext
    change d.val*p/p=d.val
    exact Nat.mul_div_left _ hp.pos
  · rw [raise_basis_blocked p d h,map_zero]

theorem raise_lower_basis {p : ℕ} (hp : p.Prime) (d : Divisor N) :
    raiseOp p (lowerOp p (basis d)) = if p ∣ d.val then basis d else 0 := by
  split_ifs with h
  · rw [lower_basis hp d h]
    have hd : (ArithmeticMovesV1.lower d h).val*p ∣ N := by
      rw [lower_mul_prime d h]; exact d.dvd_atom
    rw [raise_basis p _ hd]
    congr 1
    apply Divisor.ext
    exact lower_mul_prime d h
  · rw [lower_basis_blocked p d h,map_zero]

theorem lower_raise {p : ℕ} (hp : p.Prime) :
    lowerOp (N := N) p * raiseOp p = 1-top p := by
  apply linear_eq_of_basis
  intro d
  change lowerOp p (raiseOp p (basis d)) = basis d-top p (basis d)
  rw [lower_raise_basis hp]
  unfold top
  rw [mask_basis]
  split_ifs <;> simp_all

theorem raise_lower {p : ℕ} (hp : p.Prime) :
    raiseOp (N := N) p * lowerOp p = 1-bottom p := by
  apply linear_eq_of_basis
  intro d
  change raiseOp p (lowerOp p (basis d)) = basis d-bottom p (basis d)
  rw [raise_lower_basis hp]
  unfold bottom
  rw [mask_basis]
  split_ifs <;> simp_all

theorem same_prime_commutator {p : ℕ} (hp : p.Prime) :
    lowerOp (N := N) p * raiseOp p - raiseOp p * lowerOp p = bottom p-top p := by
  rw [lower_raise hp,raise_lower hp]
  abel

theorem raising_partial_isometry {p : ℕ} (hp : p.Prime) :
    raiseOp (N := N) p * lowerOp p * raiseOp p = raiseOp p := by
  apply linear_eq_of_basis
  intro d
  change raiseOp p (lowerOp p (raiseOp p (basis d))) = raiseOp p (basis d)
  rw [lower_raise_basis hp]
  split_ifs with h
  · rfl
  · rw [map_zero,raise_basis_blocked p d h]

theorem lowering_partial_isometry {p : ℕ} (hp : p.Prime) :
    lowerOp (N := N) p * raiseOp p * lowerOp p = lowerOp p := by
  apply linear_eq_of_basis
  intro d
  change lowerOp p (raiseOp p (lowerOp p (basis d))) = lowerOp p (basis d)
  rw [raise_lower_basis hp]
  split_ifs with h
  · rfl
  · rw [map_zero,lower_basis_blocked p d h]

omit [NeZero N] in
theorem top_idempotent (p : ℕ) : top (N := N) p * top p = top p := mask_idempotent _
omit [NeZero N] in
theorem bottom_idempotent (p : ℕ) : bottom (N := N) p * bottom p = bottom p := mask_idempotent _

theorem top_self_adjoint (p : ℕ) (x y : State (Divisor N)) :
    FiniteMatrixAdjointV1.inner (top p x) y = FiniteMatrixAdjointV1.inner x (top p y) :=
  mask_self_adjoint _ x y
theorem bottom_self_adjoint (p : ℕ) (x y : State (Divisor N)) :
    FiniteMatrixAdjointV1.inner (bottom p x) y = FiniteMatrixAdjointV1.inner x (bottom p y) :=
  mask_self_adjoint _ x y

end
end FVLT.HasseBoundaryProjectorsV1
