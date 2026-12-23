import Std
namespace GardenLift
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- Prime labels in the cyclic order 2,3,5,7,11.
def near (p q : Nat) : Bool :=
  [(2,3),(3,5),(5,7),(7,11),(11,2)].contains (p,q) ||
  [(2,3),(3,5),(5,7),(7,11),(11,2)].contains (q,p)
def legal (w : List Nat) := ((2::w).zip w).all fun e => near e.1 e.2
def toggle (d p : Nat) := if d % p = 0 then d/p else d*p
def finish (w : List Nat) := w.foldl toggle 1
def edges : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | d, p::w => let e := toggle d p; (min d e,max d e)::edges e w

-- An action of the right-angled reflection presentation.
structure Action (X : Type) where
  f : Nat → X → X
  undo : ∀ p x, f p (f p x) = x
  swap : ∀ p q, near p q = true → ∀ x, f p (f q x) = f q (f p x)

variable {X : Type}
def run (a : Action X) (x : X) (w : List Nat) := w.foldr a.f x
def push (p : Nat) : List Nat → List Nat
  | [] => [p]
  | q::w => if p=q then w else if near p q then q::push p w else p::q::w
def reduce (w : List Nat) := w.foldr push []

theorem push_sound (a : Action X) (x : X) (p : Nat) (w : List Nat) :
    run a x (push p w) = a.f p (run a x w) := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    by_cases e : p = q
    · subst p
      simp [push,run,a.undo]
    · by_cases h : near p q = true
      · simp only [push,ite_eq_right e,ite_eq_left h]
        change a.f q (run a x (push p w)) = a.f p (a.f q (run a x w))
        rw [ih,a.swap p q h]
      · simp [push,e,h,run]

theorem sound (a : Action X) (x : X) (w : List Nat) :
    run a x (reduce w) = run a x w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change run a x (push p (reduce w)) = a.f p (run a x w)
    rw [push_sound,ih]

-- Integer line witness. Two non-neighboring mirrors act at 0 and 2.
def mirror (p : Nat) (x : Int) := if p=5 then -x else if p=11 then 4-x else x
def test : Action Int where
  f := mirror
  undo := by intro p x; by_cases h : p=5 <;> by_cases k : p=11 <;> simp [mirror,h,k] <;> omega
  swap := by
    intro p q h x
    by_cases hp : p=5 ∨ p=11
    · by_cases hq : q=5 ∨ q=11
      · rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> simp [near] at h
      · simp [mirror, (not_or.mp hq).1,(not_or.mp hq).2]
    · simp [mirror, (not_or.mp hp).1,(not_or.mp hp).2]

theorem budget (w : List Nat) :
    1 - 2*(w.length : Int) ≤ run test 1 w ∧ run test 1 w ≤ 1+2*(w.length : Int) := by
  induction w with
  | nil => decide
  | cons p w ih =>
    change _ ≤ mirror p (run test 1 w) ∧ mirror p (run test 1 w) ≤ _
    rw [List.length_cons]; by_cases h : p=5 <;> by_cases k : p=11 <;> simp [mirror,h,k] <;> omega

def A : List Nat := [11,7,5,7,5,7,11,2,3,2,3,5,7,11,7,11,7,5]
def B : List Nat := [11,7,5,7,11,7,5,3,2,3,2,11,7,5,7,11,7,5]
def record : List Nat := [3,5,3,5,7,11,7,11,7,5,7,5,7,11,7,5,7,11,2,3,2,11,7,5,3,5,7,5,3,2,3,5,7,11,2,3,2,11,2,3,2,11,2,3,5,3]

theorem legal_twins : legal A ∧ legal B ∧ A.length = 18 ∧ B.length = 18 ∧
    finish A = 1 ∧ finish B = 1 := by decide +kernel
def cmpEdge (a b : Nat × Nat) := decide (a.1*2311+a.2 ≤ b.1*2311+b.2)
abbrev Edge := Nat × Nat
def put (a : Edge) : List Edge → List Edge
  | [] => [a]
  | b::t => if cmpEdge a b then a::b::t else b::put a t
theorem put_perm (a : Edge) (l : List Edge) : (put a l).Perm (a::l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    simp only [put]
    split
    · exact .refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b l)
theorem sort_perm (l : List Edge) : (l.foldr put []).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a t ih => exact (put_perm a _).trans (.cons a ih)
theorem same_edges : (edges 1 A).Perm (edges 1 B) := by
  have h : (edges 1 A).foldr put [] = (edges 1 B).foldr put [] := by decide +kernel
  apply (sort_perm (edges 1 A)).symm.trans
  rw [h]
  exact sort_perm _
theorem closed (a : Action X) (x : X) : run a x A = x := by
  rw [← sound,show reduce A = [] by decide +kernel]; rfl
theorem folded : run test 1 B ≠ 1 := by decide +kernel
theorem eight_upper : (reduce B).length = 8 := by decide +kernel
theorem eight_lower (w : List Nat) (h : run test 1 w = run test 1 B) :
    8 ≤ w.length := by
  have b := budget w
  rw [h,show run test 1 B = 17 by decide +kernel] at b
  omega

theorem recording : legal record ∧ record.length = 46 ∧ finish record = 1 ∧
    (reduce record).length = 20 ∧ run test 1 record ≠ 1 := by decide +kernel
theorem early : [4,8,12].all (fun n =>
    finish (record.take n) == 1 && reduce (record.take n) == []) = true := by decide +kernel
#print axioms same_edges
#print axioms eight_lower
#print axioms recording
end GardenLift

