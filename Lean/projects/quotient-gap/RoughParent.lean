import Mathlib
namespace RoughParent
open Finset
theorem paired (s : Finset ℕ) (g : ℕ → ℤ) (p : ℕ)
    (h : ∀ a ∈ s, g (p*a) = -g a) :
    (∑ a ∈ s, g a) + (∑ a ∈ s, g (p*a)) = 0 := by
  have e : (∑ a ∈ s, g (p*a)) = ∑ a ∈ s, -g a := sum_congr rfl h
  rw [e, sum_neg_distrib]
  ring

theorem weight (s : Finset ℕ) (w : ℕ → ℝ) (c : ℝ)
    (h : ∀ d ∈ s, c ≤ w d) : (s.card : ℝ)*c ≤ ∑ d ∈ s, w d := by
  simpa using sum_le_sum h

theorem crossing (r p W Y : ℕ) (a : r*Y ≤ W) (b : p ≤ Y)
    (c : W < r*p*Y) : r*p ≤ W ∧ W < r*p*Y :=
  ⟨(Nat.mul_le_mul_left r b).trans a, c⟩

theorem scale (W Y r : ℝ) (hr : 0 < r) (h : W < r*Y) :
    W/r+1 < Y+1 := by
  have a := (div_lt_iff₀ hr).mpr (show W < Y*r by linarith)
  linarith

theorem count (a b y m : ℝ) (ha : a ≤ 4*m) (hb : b ≤ (y+1)*m) :
    a+b ≤ (y+5)*m := by linarith

theorem force (h e a b : ℤ) (e0 : |e| < h)
    (a0 : |a| < h) (b0 : |b| < h) : b-a ≠ 3*h+e := by
  rw [abs_lt] at e0 a0 b0
  omega
end RoughParent
#print axioms RoughParent.paired
#print axioms RoughParent.weight
#print axioms RoughParent.crossing
#print axioms RoughParent.scale
#print axioms RoughParent.count
#print axioms RoughParent.force
