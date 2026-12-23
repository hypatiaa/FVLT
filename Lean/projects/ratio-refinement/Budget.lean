import Init
namespace Budget
def decay : List Nat → Prop
 | [] | [_] | [_,_] => True
 | a::b::c::xs => 4*c ≤ a ∧ decay (b::c::xs)
def start (xs : List Nat) := (xs.take 2).sum
theorem tail (xs : List Nat) (h : decay xs) : 3*xs.sum ≤ 4*start xs := by
  induction xs with
  | nil => simp [start]
  | cons a xs ih =>
    cases xs with
    | nil => simp [start]; omega
    | cons b xs =>
      cases xs with
      | nil => simp [start]; omega
      | cons c xs =>
        rw [decay] at h
        have step := ih h.2
        simp [start] at step ⊢
        omega
theorem sufficient (n x : Nat) (xs : List Nat) (h : decay xs)
    (h0 : 3*n+4*start xs ≤ 3*x.sqrt) : n+xs.sum ≤ x.sqrt := by
  have := tail xs h
  omega
end Budget
#print axioms Budget.sufficient
