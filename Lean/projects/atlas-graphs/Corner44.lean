import PrimePairSwap
open PrimePairSwap
namespace Corner44
def raw (P : List (ℕ × ℕ)) (n : ℕ) :=
  match firstHit P n with
  | none => n
  | some p => swapPair p n
def inside (X n : ℕ) : Bool := decide (X/2 < n ∧ n ≤ X)
def clip {α : Type} (W : α → Bool) (f : α → α) (x : α) := if W (f x) then f x else x

theorem bridge (P : List (ℕ × ℕ)) (X n : ℕ) :
    invFun P X n = clip (inside X) (raw P) n := by
  unfold invFun swapMap clip raw inside
  cases firstHit P n with
  | none => simp
  | some p => simp; split <;> simp_all

def two (a b c : Bool) := (a && b && !c) || (a && !b && c) || (!a && b && c)

/-- At a retained starting corner, failure is exactly one missing corner in a genuine square. -/
theorem missing {α : Type} (W : α → Bool) (f g : α → α) (x : α)
    (_hx : W x = true) (sq : f (g x) = g (f x))
    (ab : f x ≠ g x) (ad : f x ≠ g (f x)) (bd : g x ≠ g (f x)) :
    clip W g (clip W f x) ≠ clip W f (clip W g x) ↔
    two (W (f x)) (W (g x)) (W (g (f x))) = true := by
  cases ha : W (f x) <;> cases hb : W (g x) <;> cases hd : W (g (f x)) <;>
    simp [clip,ha,hb,sq,hd,two,ab,bd,Ne.symm ad]

theorem windowCriterion (P Q : List (ℕ × ℕ)) (X x : ℕ)
    (hx : inside X x = true) (sq : raw P (raw Q x) = raw Q (raw P x))
    (ab : raw P x ≠ raw Q x) (ad : raw P x ≠ raw Q (raw P x))
    (bd : raw Q x ≠ raw Q (raw P x)) :
    invFun Q X (invFun P X x) ≠ invFun P X (invFun Q X x) ↔
    two (inside X (raw P x)) (inside X (raw Q x)) (inside X (raw Q (raw P x))) = true := by
  simp only [bridge]
  exact missing _ _ _ _ hx sq ab ad bd

theorem specimen :
    raw [(7,11)] (raw [(13,19)] 5369) = 12331 ∧
    raw [(13,19)] (raw [(7,11)] 5369) = 12331 ∧
    invFun [(7,11)] 10000 (invFun [(13,19)] 10000 5369) = 7847 ∧
    invFun [(13,19)] 10000 (invFun [(7,11)] 10000 5369) = 8437 := by decide +kernel
#print axioms bridge
#print axioms missing
#print axioms windowCriterion
#print axioms specimen
end Corner44
