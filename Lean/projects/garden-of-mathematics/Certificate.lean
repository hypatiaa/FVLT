import Walker
namespace GardenLift
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

-- Finite witness for the recorded return. States are order ideals of the
-- reversed travel dependencies. Only the verified action laws matter.
abbrev State := Fin 35
def f2 (i : State) : State := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,17,19,20,23,22,21,25,24,27,26,29,28,31,30,33,32,34][i.val]?.getD 0
def f3 (i : State) : State := [0,1,2,3,4,5,6,8,7,9,10,13,12,11,15,14,16,17,18,19,20,21,22,23,26,27,24,25,30,31,28,29,32,33,34][i.val]?.getD 0
def f5 (i : State) : State := [0,1,4,5,2,3,6,7,8,9,12,14,10,15,11,13,17,16,19,18,21,20,22,23,24,25,26,27,28,29,30,31,32,34,33][i.val]?.getD 0
def f7 (i : State) : State := [1,0,3,2,5,4,7,6,9,8,11,10,14,16,12,17,13,15,20,21,18,19,24,23,22,25,26,27,28,29,30,31,32,33,34][i.val]?.getD 0
def f11 (i : State) : State := [2,3,0,1,6,7,4,5,10,11,8,9,12,13,14,15,16,17,18,22,20,24,19,25,21,23,28,29,26,27,32,33,30,31,34][i.val]?.getD 0
def height (i : State) : Nat := [20,19,19,18,18,17,17,16,15,14,14,13,13,12,12,11,11,10,9,8,8,7,7,6,6,5,5,4,4,3,3,2,2,1,0][i.val]?.getD 0
def act (p : Nat) (i : State) : State :=
  if p=2 then f2 i else
  if p=3 then f3 i else
  if p=5 then f5 i else
  if p=7 then f7 i else
  if p=11 then f11 i else
  i
theorem invol2 : ∀ i, f2 (f2 i) = i := by decide +kernel
theorem adj2 : ∀ i, f2 (f3 i) = f3 (f2 i) := by decide +kernel
theorem step2 : ∀ i, height (f2 i) ≤ height i + 1 := by decide +kernel
theorem invol3 : ∀ i, f3 (f3 i) = i := by decide +kernel
theorem adj3 : ∀ i, f3 (f5 i) = f5 (f3 i) := by decide +kernel
theorem step3 : ∀ i, height (f3 i) ≤ height i + 1 := by decide +kernel
theorem invol5 : ∀ i, f5 (f5 i) = i := by decide +kernel
theorem adj5 : ∀ i, f5 (f7 i) = f7 (f5 i) := by decide +kernel
theorem step5 : ∀ i, height (f5 i) ≤ height i + 1 := by decide +kernel
theorem invol7 : ∀ i, f7 (f7 i) = i := by decide +kernel
theorem adj7 : ∀ i, f7 (f11 i) = f11 (f7 i) := by decide +kernel
theorem step7 : ∀ i, height (f7 i) ≤ height i + 1 := by decide +kernel
theorem invol11 : ∀ i, f11 (f11 i) = i := by decide +kernel
theorem adj11 : ∀ i, f11 (f2 i) = f2 (f11 i) := by decide +kernel
theorem step11 : ∀ i, height (f11 i) ≤ height i + 1 := by decide +kernel
theorem undo_act (p : Nat) (i : State) : act p (act p i) = i := by
  unfold act
  split <;> first | exact invol2 i | skip
  split <;> first | exact invol3 i | skip
  split <;> first | exact invol5 i | skip
  split <;> first | exact invol7 i | skip
  split <;> first | exact invol11 i | rfl

theorem swap_act (p q : Nat) (h : near p q = true) (i : State) :
    act p (act q i) = act q (act p i) := by
  simp [near] at h
  rcases h with h|h <;> rcases h with h|h|h|h|h <;>
    rcases h with ⟨rfl,rfl⟩ <;> first
    | exact adj2 i | exact adj3 i | exact adj5 i | exact adj7 i | exact adj11 i
    | exact (adj2 i).symm | exact (adj3 i).symm | exact (adj5 i).symm
    | exact (adj7 i).symm | exact (adj11 i).symm

def cert : Action State := ⟨act,undo_act,swap_act⟩
theorem step_act (p : Nat) (i : State) : height (act p i) ≤ height i + 1 := by
  unfold act
  repeat first | exact step2 i | exact step3 i | exact step5 i | exact step7 i | exact step11 i | split | omega

theorem word_bound (w : List Nat) : height (run cert 34 w) ≤ w.length := by
  induction w with
  | nil => decide +kernel
  | cons p w ih => exact Nat.le_trans (step_act p (run cert 34 w)) (Nat.succ_le_succ ih)
theorem twenty_lower (w : List Nat) (h : run cert 34 w = run cert 34 record) :
    20 ≤ w.length := by
  have hw := word_bound w
  rw [h, show height (run cert 34 record) = 20 by decide +kernel] at hw
  exact hw
#print axioms twenty_lower
end GardenLift
