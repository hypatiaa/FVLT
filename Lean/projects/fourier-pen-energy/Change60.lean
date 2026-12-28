import Mathlib
open Finset
namespace Change60
def part (s : Finset ℕ) (k : ℕ → ℕ → ℤ) :=
  ∑ a ∈ s, ∑ b ∈ s, k a b

theorem insert_one (s : Finset ℕ) (k : ℕ → ℕ → ℤ)
    (sym : ∀ i j, k i j = k j i) (diag : ∀ i, k i i = 0)
    (a : ℕ) (ha : a ∉ s) :
    part (insert a s) k = part s k + 2 * ∑ j ∈ s, k a j := by
  unfold part
  simp only [sum_insert ha,diag,sum_add_distrib]
  have h : ∑ i ∈ s, k i a = ∑ i ∈ s, k a i :=
    sum_congr rfl fun i _ => sym i a
  rw [h]
  ring

theorem change (s : Finset ℕ) (k : ℕ → ℕ → ℤ)
    (sym : ∀ i j, k i j = k j i) (diag : ∀ i, k i i = 0)
    (a b : ℕ) (ha : a ∉ s) (hb : b ∉ s) (hne : a ≠ b) (opp : k a b = -1) :
    part (insert a (insert b s)) k - part s k =
    2 * ((∑ j ∈ s, (k a j + k b j)) - 1) := by
  rw [insert_one _ k sym diag a (by simp [hne,ha]),insert_one _ k sym diag b hb,
    sum_insert hb,opp,sum_add_distrib]
  ring

theorem joint (s : Finset ℕ) (k : ℕ → ℕ → ℤ)
    (sym : ∀ i j, k i j = k j i) (diag : ∀ i, k i i = 0)
    (a b : ℕ) (ha : a ∉ s) (hb : b ∉ s) (hne : a ≠ b) (opp : k a b = -1)
    (cancel : ∀ j ∈ s, k a j + k b j = 0) :
    part s k = part (insert a (insert b s)) k + 2 := by
  have h := change s k sym diag a b ha hb hne opp
  rw [sum_eq_zero cancel] at h
  omega
#print axioms change
#print axioms joint
end Change60
