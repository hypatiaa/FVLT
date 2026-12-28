import Mathlib
open Finset
namespace Boundary04

theorem moving_sum (f g : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, (f (i+1) - f i) * g (i+1)) =
    f n * g n - f 0 * g 0 - ∑ i ∈ range n, f i * (g (i+1) - g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

theorem moving_corner (f g : ℕ → ℤ) (n : ℕ) (A : ℤ) (h : f 0 = 0) :
    A^2 + 2 * (∑ i ∈ range n, (f (i+1) - f i) * g (i+1)) =
    A * (A + 2*f n) - 2 * (f n * (A - g n) +
      ∑ i ∈ range n, f i * (g (i+1) - g i)) := by
  rw [moving_sum, h]
  ring

theorem nested_half (n : ℕ) :
    Nat.sqrt ((Nat.sqrt (n*n/2))^2/2) ≤ n/2 := by
  have h := Nat.sqrt_le (n*n/2)
  have k := Nat.sqrt_le ((Nat.sqrt (n*n/2))^2/2)
  simp only [← sq] at h k ⊢
  generalize Nat.sqrt ((Nat.sqrt (n^2/2))^2/2) = z at *
  have h2 : 4*z^2 ≤ n^2 := by omega
  have : 2*z ≤ n := by nlinarith
  omega

theorem edge_width (X h : ℕ) (hp : 0 < h) (hl : 2*h*h ≤ X)
    (hu : X < 2*(h+1)*(h+1)) :
    h ≤ X/(2*h) ∧ X/(2*h) ≤ h+2 := by
  have hd : 0 < 2*h := by omega
  constructor
  · exact (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)
  · have ht := (Nat.div_lt_iff_lt_mul hd).mpr (show X < (h+3)*(2*h) by nlinarith)
    omega

#print axioms edge_width
#print axioms moving_sum
#print axioms moving_corner
#print axioms nested_half
end Boundary04
