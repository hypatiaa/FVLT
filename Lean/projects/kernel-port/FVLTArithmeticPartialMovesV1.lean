import FVLTPartialMovesV1

/-! Explicit conjugation of partial coordinate maps to arithmetic divisors. -/
namespace FVLT.ArithmeticPartialMovesV1
open DivisorAtlasV1 ArithmeticMovesV1 CoordinateEquivalenceV1 PartialMovesV1
noncomputable section

def transport {A B : Type*} (f : A ≃ B) (u : B → Option B) (x : A) : Option A :=
  (u (f x)).map f.symm

theorem transport_bind {A B : Type*} (f : A ≃ B) (u v : B → Option B) (x : A) :
    (transport f u x).bind (transport f v) = transport f (fun y => (u y).bind v) x := by
  unfold transport
  cases h : u (f x) <;> simp [h]

theorem transport_commute {A B : Type*} (f : A ≃ B) (u v : B → Option B)
    (h : ∀ y, (u y).bind v = (v y).bind u) (x : A) :
    (transport f u x).bind (transport f v) = (transport f v x).bind (transport f u) := by
  rw [transport_bind,transport_bind]
  unfold transport
  exact congrArg (Option.map f.symm) (h (f x))

def up {N : ℕ} (hN : N ≠ 0) (p : ℕ) : Divisor N → Option (Divisor N) :=
  transport (coordinateEquiv hN) (fun x => ColoredMovesV1.raise? x p)

def down {N : ℕ} (hN : N ≠ 0) (p : ℕ) : Divisor N → Option (Divisor N) :=
  transport (coordinateEquiv hN) (fun x => ColoredMovesV1.lower? x p)

theorem up_eq_arithmetic_raise {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (d : Divisor N) (h : ColoredMovesV1.CanRaise (coordinates hN d) p) :
    up hN p d = some (ArithmeticMovesV1.raise hN hp d h) := by
  unfold up transport
  change (ColoredMovesV1.raise? (coordinates hN d) p).map _ = _
  simp only [ColoredMovesV1.raise?,show (coordinates hN d).value p<N.factorization p from h,
    dite_true,Option.map_some]
  apply congrArg some
  apply (coordinateEquiv hN).injective
  rw [Equiv.apply_symm_apply]
  change ColoredMovesV1.raise (coordinates hN d) p h = coordinates hN (ArithmeticMovesV1.raise hN hp d h)
  exact (coordinates_raise hN hp d h).symm

theorem down_eq_arithmetic_lower {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (d : Divisor N) (h : p ∣ d.val) :
    down hN p d = some (ArithmeticMovesV1.lower d h) := by
  unfold down transport
  change (ColoredMovesV1.lower? (coordinates hN d) p).map _ = _
  simp only [ColoredMovesV1.lower?,show 0<(coordinates hN d).value p from lower_coordinate_admissible hN hp d h,
    dite_true,Option.map_some]
  apply congrArg some
  apply (coordinateEquiv hN).injective
  rw [Equiv.apply_symm_apply]
  change ColoredMovesV1.lower (coordinates hN d) p (lower_coordinate_admissible hN hp d h) =
    coordinates hN (ArithmeticMovesV1.lower d h)
  exact (coordinates_lower_bounded hN hp d h).symm

theorem up_commute {N p q : ℕ} (hN : N ≠ 0) (hpq : p≠q) (d : Divisor N) :
    (up hN p d).bind (up hN q) = (up hN q d).bind (up hN p) :=
  transport_commute (coordinateEquiv hN) _ _ (fun x => raise_partial_commute x p q hpq) d

theorem down_commute {N p q : ℕ} (hN : N ≠ 0) (hpq : p≠q) (d : Divisor N) :
    (down hN p d).bind (down hN q) = (down hN q d).bind (down hN p) :=
  transport_commute (coordinateEquiv hN) _ _ (fun x => lower_partial_commute x p q hpq) d

theorem down_up_commute {N p q : ℕ} (hN : N ≠ 0) (hpq : p≠q) (d : Divisor N) :
    (down hN p d).bind (up hN q) = (up hN q d).bind (down hN p) :=
  transport_commute (coordinateEquiv hN) _ _ (fun x => lower_raise_partial_commute x p q hpq) d

end
end FVLT.ArithmeticPartialMovesV1
