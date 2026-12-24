import Exit
open Finset
namespace WindCap.Exit
-- S consists of all slots reachable through a common positive bill.
-- L is the scaled exact load, U its rounded upper bound, d bounds rounding loss.
theorem capacityExit {J : Type} (S : Finset J) (L U d s : J → ℚ) (H B : ℚ)
    (pos : ∀ j ∈ S, 1 ≤ s j)
    (up : ∀ j ∈ S, U j ≤ L j + d j) (lo : ∀ j ∈ S, 0 ≤ U j)
    (budget : ∑ j ∈ S, L j ≤ B)
    (cap : 2*B + 3*(∑ j ∈ S, d j) < S.card*H) :
    ∃ j ∈ S, (s j + 1)*U j + s j*d j ≤ s j*H := by
  by_contra! h
  have b : ∀ j ∈ S, H ≤ 2*L j+3*d j := by
    intro j hj
    have a := h j hj
    have c := mul_nonneg (sub_nonneg.mpr (pos j hj)) (lo j hj)
    have e : H < 2*U j+d j := by
      apply lt_of_mul_lt_mul_left _ (by linarith [pos j hj] : 0 ≤ s j)
      nlinarith only [a,c]
    linarith [up j hj]
  have a := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at a
  linarith

theorem persistent (s H U d : ℕ) (k V : ℕ → ℕ)
    (ph : 0 < H) (ps : 0 < s) (init : k 0 = 4*s)
    (load : ∀ n, s*V n ≤ k n*U+s*d)
    (reserve : (s+1)*U+s*d ≤ s*H)
    (step : ∀ n, k (n+1) = clipScore H (V n) (k n)) :
    ∀ n, s+1 ≤ k n := by
  intro n
  induction n with
  | zero => omega
  | succ n ih => rw [step]; exact protect s _ _ H U _ d ph ps ih (load n) reserve
#print axioms capacityExit
#print axioms persistent
end WindCap.Exit

namespace WindCap.Exit
open Finset
-- Remove the overloaded slot. Its load already accounts for more than 2H.
theorem spare {J : Type} [DecidableEq J] (S : Finset J) (L U d s : J → ℚ) (H B : ℚ)
    (pos : ∀ j ∈ S, 1 ≤ s j) (up : ∀ j ∈ S, U j ≤ L j+d j)
    (lo : ∀ j ∈ S, 0 ≤ U j) (cost : ∀ j ∈ S, 0 ≤ d j)
    (budget : ∑ j ∈ S, L j ≤ B) (k : J) (hk : k ∈ S) (high : 2*H < L k)
    (cap : 2*B + 3*(∑ j ∈ S, d j) ≤ S.card*H + 3*H) :
    ∃ j ∈ S, j ≠ k ∧ (s j+1)*U j+s j*d j ≤ s j*H := by
  have sub := erase_subset k S
  have eq : ((S.erase k).card : ℚ) + 1 = S.card := by
    exact_mod_cast card_erase_add_one hk
  have price : 2*(B-L k)+3*(∑ j ∈ S.erase k, d j) < (S.erase k).card*H := by
    rw [← add_sum_erase S d hk] at cap
    rw [← eq] at cap; linarith [cost k hk]
  have cash : ∑ j ∈ S.erase k, L j ≤ B-L k := by
    rw [← add_sum_erase S L hk] at budget
    linarith
  obtain ⟨j,hj,good⟩ := capacityExit (S.erase k) L U d s H (B-L k)
    (fun i h => pos i (sub h)) (fun i h => up i (sub h)) (fun i h => lo i (sub h)) cash price
  exact ⟨j,sub hj,(mem_erase.mp hj).1,good⟩
#print axioms spare
end WindCap.Exit
