import Ruliology.CellularAutomata.Rule30LightCone
import Ruliology.CellularAutomata.Rule30Prize

namespace PhaseCone
open Ruliology.CellularAutomata Rule30Prize Rule30Jen Rule30Realization
open Rule30ZeroBoundaryBarriers Rule30LightCone

theorem restart (a n : Nat) : evol (cell a) n 0 = center (a+n) := by
  have h : cell a = evol seed a := funext fun p => (evol_seed a p).symm
  rw [h,evol_restart, evol_seed]
  rfl

theorem earlier {a b n : Nat}
    (same : ∀ q : Int, 0 - (n:Int) < q → q ≤ 0 + (n:Int) → cell a q = cell b q)
    (diff : cell a (0 - (n:Int)) ≠ cell b (0 - (n:Int))) :
    center (a+n) ≠ center (b+n) := by
  have flip : cell a (0 - (n:Int)) = !cell b (0 - (n:Int)) := by
    cases e : cell b (0 - (n:Int)) <;> cases f : cell a (0 - (n:Int)) <;> simp_all
  rw [← restart, ← restart b, evol_flip_leftmost n 0 same flip]
  cases evol (cell b) n 0 <;> decide

theorem lane {T P : Nat} (per : ∀ t, T ≤ t → center (t+P) = center t)
    {a b : Nat} (ha : T ≤ a) (hb : T ≤ b) (res : a%P=b%P) (n : Nat) :
    center (a+n) = center (b+n) := by
  have shift (x : Nat) (hx : T ≤ x) (m : Nat) :
      center (x+n+P*m) = center (x+n) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]
  rw [← shift a ha (b/P), ← shift b hb (a/P)]
  congr 1
  have h := Nat.mod_add_div a P
  have g := Nat.mod_add_div b P
  omega

theorem west_unique {a b t : Nat}
    (right : ∀ q : Int, 0 < q → q ≤ (t:Int) → cell a q = cell b q)
    (agree : ∀ n ≤ t, center (a+n) = center (b+n)) :
    ∀ n ≤ t, cell a (0 - (n:Int)) = cell b (0 - (n:Int)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : cell a (0 - (n:Int)) = cell b (0 - (n:Int))
    · exact h
    apply False.elim
    refine earlier ?_ h (agree n hn)
    intro q l r
    by_cases pos : 0 < q
    · exact right q pos (by omega)
    have eq : q = 0 - (((-q).toNat):Int) := by omega
    exact eq.symm ▸ ih (-q).toNat (by omega) (by omega)

theorem sparse_lane {T P : Nat} (per : ∀ t, T ≤ t → center (t+P) = center t)
    {a b t : Nat} (ha : T ≤ a) (hb : T ≤ b) (res : a%P=b%P)
    (right : ∀ q : Int, 0 < q → q ≤ (t:Int) → cell a q = cell b q) :
    ∀ n ≤ t, cell a (0 - (n:Int)) = cell b (0 - (n:Int)) :=
  west_unique right (fun n _ => lane per ha hb res n)

end PhaseCone
