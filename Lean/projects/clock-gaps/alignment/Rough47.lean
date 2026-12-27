import Prefix47
open Finset Prefix47
namespace Rough47
variable {α β : Type} [DecidableEq β]

-- x i is the signed sum of rough endpoints in horizontal block i.
-- The empty signature in each aligned cell j counts the corresponding pairs.
theorem lower (blocks cells : Finset ℕ) (x : ℕ → ℤ)
    (a : ℕ → Finset α) (w : ℕ → α → ℤ) (k : ℕ → α → β) (empty : β)
    (N : ℤ) (pairing : (∑ i ∈ blocks, x i ^ 2) =
       N + 2 * ∑ j ∈ cells, bucket (a j) (w j) (k j) empty)
    (H : ℤ) (hh : 0 ≤ H)
    (many : (blocks.card:ℤ)*(N+2*H) < (∑ i ∈ blocks, x i)^2) :
    H^2 < (cells.card:ℤ)*∑ j ∈ cells, kept (a j) (w j) (k j) := by
  let y := fun j => bucket (a j) (w j) (k j) empty
  have h : (∑ i ∈ blocks, x i)^2 ≤ (blocks.card:ℤ)*(N+2*∑ j ∈ cells, y j) := by
    simpa [pairing,y] using (sum_mul_sq_le_sq_mul_sq blocks (fun _ => (1:ℤ)) x)
  have ht : H < ∑ j ∈ cells, y j := by
    by_contra! e
    exact many.not_ge (h.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity)))
  have h' : (∑ j ∈ cells, y j)^2 ≤ (cells.card:ℤ)*∑ j ∈ cells, y j ^ 2 := by
    simpa using (sum_mul_sq_le_sq_mul_sq cells (fun _ => (1:ℤ)) y)
  exact lt_of_lt_of_le (by nlinarith : H^2 < (∑ j ∈ cells, y j)^2)
    (h'.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => empty_bound _ _ _ _) (by positivity)))

theorem need (C H B E A S : ℤ) (c : 0 ≤ C) (enough : C*B ≤ H^2)
    (lower_bound : H^2 < C*A) (joint : E = A+S) (budget : E ≤ B) :
    S < 0 ∧ C*(-S) > H^2-C*B := by
  have h := mul_le_mul_of_nonneg_left budget c
  rw [joint,mul_add] at h
  constructor
  · by_contra! e
    have := mul_nonneg c e
    linarith
  · linarith
#print axioms lower
#print axioms need
end Rough47
