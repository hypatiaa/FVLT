import Mathlib
open Finset
namespace Pooled

-- P counts primes, C sums composite signs in each aligned block.
-- A prime in [Y,2Y) has no distinct multiple there.
theorem coprimePrime (p b Y : ℕ) (hp : p.Prime) (lo : Y ≤ p)
    (pos : 0 < b) (hi : b < 2*Y) (ne : b ≠ p) : p.Coprime b := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  rintro ⟨k,h⟩
  have hk : 2 ≤ k := by
    by_contra! bad
    interval_cases k <;> simp_all
  have := Nat.mul_le_mul_left p hk
  omega

theorem mixedBlock (s : Finset ℕ) (P C : ℕ → ℝ) :
    (∑ i ∈ s, -P i * C i) + (∑ i ∈ s, P i ^ 2) =
      ∑ i ∈ s, P i * (P i - C i) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl (by intros; ring)

theorem necessary (s : Finset ℕ) (P C : ℕ → ℝ) (K : ℝ)
    (energy : ∑ i ∈ s, (P i - C i)^2 ≤ K) :
    ((∑ i ∈ s, -P i * C i) + (∑ i ∈ s, P i ^ 2))^2 ≤
     (∑ i ∈ s, P i ^ 2) * K := by
  rw [mixedBlock]
  exact (Finset.sum_mul_sq_le_sq_mul_sq s P (fun i => P i - C i)).trans
    (mul_le_mul_of_nonneg_left energy (sum_nonneg fun _ _ => sq_nonneg _))

-- A uniform layer bound requires payment in the right coordinates.
theorem poolingFails (G : ℕ) (B : ℤ) (hb : 0 ≤ B) :
    ∃ H PC : Fin (2*(G+1)) → ℤ,
      (∀ t, PC t ≤ 0) ∧ (∑ t, (H t + PC t)) = 0 ∧
      G < (univ.filter fun t => B < H t + PC t).card := by
  let s : Finset (Fin (2*(G+1))) := univ.filter fun t => t.val < G+1
  have card : s.card = G+1 := by
    let i : Fin (G+1) → Fin (2*(G+1)) := fun t => ⟨t.val, by omega⟩
    have h : s = univ.image i := by
      ext t
      simp only [s, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun ht => ⟨⟨t.val,ht⟩,rfl⟩, by
        rintro ⟨a,rfl⟩; exact a.isLt⟩
    rw [h, card_image_of_injective _ (show Function.Injective i from
      fun a b h => Fin.ext (congrArg (fun z : Fin (2*(G+1)) => z.val) h)), card_univ, Fintype.card_fin]
  refine ⟨fun _ => B+1, fun t => if t ∈ s then 0 else -2*(B+1), ?_, ?_, ?_⟩
  · intro t; dsimp; split <;> omega
  · rw [sum_add_distrib, sum_ite, sum_const, sum_const, sum_const]
    simp [filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ s), card]
    ring
  · have sub : s ⊆ univ.filter (fun t => B < B+1 + (if t ∈ s then 0 else -2*(B+1))) := by
      intro t ht
      simp [ht]
    exact lt_of_lt_of_le (by omega : G < s.card) (card_le_card sub)
#print axioms coprimePrime
#print axioms necessary
#print axioms poolingFails
end Pooled
