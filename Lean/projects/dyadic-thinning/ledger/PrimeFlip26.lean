import Inversion26
open Finset Disp23 Disp24
namespace Disp26
def flip (p n : ℕ) : ℤ := if p ∣ n then -1 else 1
def primitiveEdge (X r i : ℕ) := if (X/2+1+i).gcd r = 1 then edge X r i else 0
def affected (X r p : ℕ) := ∑ i ∈ range (X-X/2-r),
    if p ∣ X/2+1+i ∨ p ∣ X/2+1+i+r then primitiveEdge X r i else 0
def changed (X r p : ℕ) := ∑ i ∈ range (X-X/2-r),
    flip p (X/2+1+i) * flip p (X/2+1+i+r) * primitiveEdge X r i
theorem change (X r p : ℕ) (hp : 1 < p) :
    changed X r p = layer X r 1 - 2*affected X r p := by
  unfold changed layer affected
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  let n := X/2+1+i
  have h : p ∣ n → p ∣ n+r → n.gcd r ≠ 1 := by
    intro a b e
    have q := Nat.dvd_gcd a ((Nat.dvd_add_right a).mp b)
    rw [e] at q
    exact (not_le.mpr hp) (Nat.le_of_dvd (by decide) q)
  change flip p n * flip p (n+r) * (if n.gcd r = 1 then edge X r i else 0) =
    (if n.gcd r = 1 then edge X r i else 0) - 2 * (if p ∣ n ∨ p ∣ n+r then (if n.gcd r = 1 then edge X r i else 0) else 0)
  unfold flip
  split_ifs <;> grind
theorem invisible (X r p : ℕ) (hp : 1 < p) (hr : p ∣ r) :
    affected X r p = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases h : p ∣ X/2+1+i ∨ p ∣ X/2+1+i+r
  · have a : p ∣ X/2+1+i := h.elim id (fun z => (Nat.dvd_add_left hr).mp z)
    have b : (X/2+1+i).gcd r ≠ 1 := by
      intro e
      have t := Nat.dvd_gcd a hr
      rw [e] at t
      exact (not_le.mpr hp) (Nat.le_of_dvd (by decide) t)
    simp [primitiveEdge,b]
  · simp [h]
def cross (X H p : ℕ) := ∑ r ∈ shifts H, affected X r p * (layer X r 1 - affected X r p)
theorem response (X H p : ℕ) (hp : 1 < p) :
    (∑ r ∈ shifts H, changed X r p ^ 2) = energy X H 1 - 4 * cross X H p := by
  unfold energy cross
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  rw [change X r p hp]
  ring
theorem unchanged (X H p : ℕ) (hp : 1 < p) :
    (∑ r ∈ shifts H, changed X r p ^ 2) = energy X H 1 ↔ cross X H p = 0 := by
  rw [response X H p hp]
  omega
#print axioms change
#print axioms invisible
#print axioms response
#print axioms unchanged
end Disp26
