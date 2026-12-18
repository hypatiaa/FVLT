import Std
namespace MixedBudget
-- Local rank ceilings from the external 144-cell support calculation.
def cap (n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then 12 else if n = 2 then 30 else
  if n = 3 then 42 else if n = 4 then 48 else if n = 5 then 54 else
  if n = 6 then 60 else if n = 7 then 64 else 66

theorem large (n : Nat) (h : n ≥ 1) :
    2880 * cap n ≤ 12*2880 + 8640*(n-1) + 97920 := by
  unfold cap
  repeat' first | omega | split

theorem middle (n : Nat) (h : n ≥ 1) :
    720 * cap n ≤ 12*720 + 8640*(n-1) + 4320 := by
  unfold cap
  repeat' first | omega | split

theorem small (w n : Nat) (hw : w ≤ 480) (h : n ≥ 1) :
    w * cap n ≤ 12*w + 8640*(n-1) := by
  have c : cap n ≤ 12 + 18*(n-1) := by unfold cap; repeat' first | omega | split
  have t := Nat.mul_le_mul_left w c
  rw [Nat.mul_add, ← Nat.mul_assoc w 18] at t
  have v := Nat.mul_le_mul_right (n-1) (show w*18 ≤ 8640 by omega)
  omega

abbrev Groups := List (Nat × Nat)
def value (gs : Groups) := (gs.map fun a => a.1 * cap a.2).sum
def weight (gs : Groups) := (gs.map Prod.fst).sum
def count (gs : Groups) := (gs.map Prod.snd).sum

theorem rest (gs : Groups) (ok : ∀ a ∈ gs, a.1 ≤ 480 ∧ 1 ≤ a.2) :
    value gs + 8640*gs.length ≤ 12*weight gs + 8640*count gs := by
  induction gs with
  | nil => simp [value,weight,count]
  | cons x xs ih =>
    have h := ok x (by simp)
    have hx := small x.1 x.2 h.1 h.2
    have hr := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    simp only [value,weight,count,List.map_cons,List.sum_cons,List.length_cons] at hr ⊢
    omega

-- Conditional arithmetic implication only. The Fourier premises are external.
theorem ceiling (a b : Nat) (gs : Groups) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (len : gs.length = 14) (sum : weight gs = 1405)
    (ok : ∀ t ∈ gs, t.1 ≤ 480 ∧ 1 ≤ t.2)
    (injectiveCost : 240240 ≤ 2880*cap a + 720*cap b + value gs) :
    26 ≤ a+b+count gs ∧ 240-(a+b+count gs) ≤ 214 := by
  have x := large a ha
  have y := middle b hb
  have z := rest gs ok
  omega
#print axioms ceiling
end MixedBudget
