import GearboxStrict
import Mathlib.Combinatorics.Hall.Finite
open Finset
namespace SingleBill
variable {I J : Type} [Finite I] [DecidableEq J]
def CanAssign (e : I → Finset J) (C : ℕ) :=
  ∃ f : I → J × Fin C, Function.Injective f ∧ ∀ i, (f i).1 ∈ e i
theorem capacity (e : I → Finset J) (C : ℕ) :
    CanAssign e C ↔ ∀ s : Finset I, s.card ≤ (s.biUnion e).card*C := by
  classical
  let t := fun i => (e i) ×ˢ (univ : Finset (Fin C))
  have h (s : Finset I) : s.biUnion t = (s.biUnion e) ×ˢ (univ : Finset (Fin C)) := by
    ext p
    simp [t]
  have a := Finset.all_card_le_biUnion_card_iff_existsInjective' t
  simpa [h,CanAssign,t] using a.symm
theorem forced (e : I → Finset J) (s : Finset I) (C : ℕ)
    (a : s.card = 551) (b : (s.biUnion e).card = 2) (ok : CanAssign e C) :
    276 ≤ C := by
  have z := (capacity e C).mp ok s
  rw [a,b] at z
  omega
end SingleBill
noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage.WordGates
open Matrix
def ray (M j : ℕ) := ((M-1)*j) % (2*M)
theorem ray_digit {M : ℕ} (h : 0 < M) (i j : Fin M)
    (eq : ray M i.val = ray M j.val) : i = j := by
  have a : Nat.ModEq (2*M) ((M-1)*i.val) ((M-1)*j.val) := eq
  have b := a.of_dvd (show M ∣ 2*M by simp)
  have c := b.add_right i.val
  rw [show (M-1)*i.val+i.val=M*i.val by rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (by nlinarith)]] at c
  have d := c.add_right j.val
  rw [Nat.add_right_comm ((M-1)*j.val),show (M-1)*j.val+j.val=M*j.val by rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (by nlinarith)]] at d
  unfold Nat.ModEq at d
  simp [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at d
  exact Fin.ext d.symm

def signs (k : Bool) (i : Fin 4) : ℂ := if k && i.val % 2 == 1 then -1 else 1
theorem sameRays : (∀ i, ‖signs true i‖ = ‖signs false i‖) ∧
    (S 4 *ᵥ signs true) 0 = 0 ∧ (S 4 *ᵥ signs false) 0 ≠ 0 := by
  constructor
  · intro i
    simp [signs];split <;> simp
  · norm_num [mulVec,dotProduct,S,F,Fin.sum_univ_succ,signs,Real.sqrt_eq_rpow]
end Ratioque.GearboxGauss.ShiftAverage.WordGates
#print axioms SingleBill.capacity
#print axioms SingleBill.forced
open Ratioque.GearboxGauss.ShiftAverage.WordGates
#print axioms ray_digit
#print axioms sameRays
