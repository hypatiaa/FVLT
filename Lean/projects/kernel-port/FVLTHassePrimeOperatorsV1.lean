import FVLTFiniteMatrixAdjointV1
import FVLTFinitePrimeProductV1

/-! Coefficient-free prime moves on the actual finite divisor basis, before optional spin weighting. -/
namespace FVLT.HassePrimeOperatorsV1
open DivisorAtlasV1 ArithmeticMovesV1 FiniteMatrixAdjointV1
noncomputable section
variable {N : ℕ} [NeZero N]

def raisingMatrix (p : ℕ) : Matrix (Divisor N) (Divisor N) ℂ :=
  fun d e => if d.val=e.val*p then 1 else 0
def loweringMatrix (p : ℕ) : Matrix (Divisor N) (Divisor N) ℂ :=
  fun d e => if e.val=d.val*p then 1 else 0

def raiseOp (p : ℕ) := action (raisingMatrix (N := N) p)
def lowerOp (p : ℕ) := action (loweringMatrix (N := N) p)

omit [NeZero N] in
theorem raising_adjoint_matrix (p : ℕ) :
    (raisingMatrix (N := N) p).conjTranspose=loweringMatrix p := by
  ext d e
  simp [raisingMatrix,loweringMatrix,Matrix.conjTranspose_apply]

theorem raise_lower_adjoint (p : ℕ) (x y : State (Divisor N)) :
    inner (raiseOp p x) y = inner x (lowerOp p y) := by
  rw [raiseOp,action_adjoint,raising_adjoint_matrix]
  rfl

theorem raise_basis (p : ℕ) (e : Divisor N) (h : e.val*p ∣ N) :
    raiseOp p (basis e) = basis (⟨e.val*p,h⟩ : Divisor N) := by
  funext d
  rw [raiseOp,action_basis]
  have he : d.val=e.val*p ↔ d=(⟨e.val*p,h⟩ : Divisor N) :=
    ⟨fun he => Divisor.ext he,fun he => congrArg Divisor.val he⟩
  simp [raisingMatrix,he,basis,Pi.single_apply]

theorem raise_basis_blocked (p : ℕ) (e : Divisor N) (h : ¬e.val*p ∣ N) :
    raiseOp p (basis e) = 0 := by
  funext d
  rw [raiseOp,action_basis]
  have he : d.val≠e.val*p := by intro he; exact h (he ▸ d.dvd_atom)
  simp [raisingMatrix,he]

theorem lower_basis {p : ℕ} (hp : p.Prime) (e : Divisor N) (h : p∣e.val) :
    lowerOp p (basis e) = basis (ArithmeticMovesV1.lower e h) := by
  funext d
  rw [lowerOp,action_basis]
  have he : e.val=d.val*p ↔ d=ArithmeticMovesV1.lower e h := by
    constructor
    · intro he
      apply Divisor.ext
      change d.val=e.val/p
      rw [he,Nat.mul_div_left _ hp.pos]
    · rintro rfl
      exact (lower_mul_prime e h).symm
  simp [loweringMatrix,he,basis,Pi.single_apply]

theorem lower_basis_blocked (p : ℕ) (e : Divisor N) (h : ¬p∣e.val) : lowerOp p (basis e) = 0 := by
  funext d
  rw [lowerOp,action_basis]
  have he : e.val≠d.val*p := by
    intro he
    apply h
    rw [he]
    exact dvd_mul_left p d.val
  simp [loweringMatrix,he]

def doubledWeight (p : ℕ) (d : Divisor N) : ℤ :=
  2*(d.val.factorization p:ℤ)-(N.factorization p:ℤ)

theorem weight_raise {p : ℕ} (hp : p.Prime) (d : Divisor N)
    (h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p) :
    doubledWeight p (ArithmeticMovesV1.raise (NeZero.ne N) hp d h) = doubledWeight p d+2 := by
  have he := congrFun (factorization_prime_step (NeZero.ne N) hp d
    (ArithmeticMovesV1.raise (NeZero.ne N) hp d h) rfl) p
  simp only [coordinates,ColoredMovesV1.rawRaise] at he
  unfold doubledWeight
  rw [he]
  push_cast
  ring

theorem raise_basis_actual {p : ℕ} (hp : p.Prime) (d : Divisor N)
    (h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p) :
    raiseOp p (basis d) = basis (ArithmeticMovesV1.raise (NeZero.ne N) hp d h) :=
  raise_basis p d ((canRaise_iff_mul_dvd (NeZero.ne N) hp d).mp h)

theorem weight_lower {p : ℕ} (hp : p.Prime) (d : Divisor N) (h : p∣d.val) :
    doubledWeight p (ArithmeticMovesV1.lower d h) = doubledWeight p d-2 := by
  have he := congrFun (factorization_prime_step (NeZero.ne N) hp (ArithmeticMovesV1.lower d h)
    d (lower_mul_prime d h).symm) p
  simp only [coordinates,ColoredMovesV1.rawRaise] at he
  unfold doubledWeight
  rw [he]
  push_cast
  ring

theorem weight_bounds (p : ℕ) (d : Divisor N) :
    -(N.factorization p:ℤ)≤doubledWeight p d ∧ doubledWeight p d≤(N.factorization p:ℤ) := by
  have hb := (encode (NeZero.ne N) d).property p
  have hbi : (d.val.factorization p:ℤ)≤(N.factorization p:ℤ) := by exact_mod_cast hb
  have hz : (0:ℤ)≤(d.val.factorization p:ℤ) := Int.natCast_nonneg _
  unfold doubledWeight
  omega

end
end FVLT.HassePrimeOperatorsV1
