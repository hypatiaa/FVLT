import ExclusiveSupply

/-!
# Hall excess for nested neighborhoods

The index increases outward along a single collar. The finite sets are the
fresh neighbors after reserving any neighbors already counted elsewhere.
-/

namespace FVLT.HallCollar

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

def excess (neighbors : ℕ → Finset α) (chosen : Finset ℕ) : ℤ :=
  (chosen.card : ℤ) - ((chosen.biUnion neighbors).card : ℤ)

/-- The largest selected index supplies every neighbor of the selection. -/
theorem neighborhood_eq_last (neighbors : ℕ → Finset α)
    (nested : Monotone neighbors) (chosen : Finset ℕ) (k : ℕ)
    (hk : k ∈ chosen) (bound : ∀ j ∈ chosen, j ≤ k) :
    chosen.biUnion neighbors = neighbors k := by
  ext x
  simp only [mem_biUnion]
  exact ⟨fun ⟨j, hj, hx⟩ => nested (bound j hj) hx, fun hx => ⟨k, hk, hx⟩⟩

theorem prefix_excess (neighbors : ℕ → Finset α) (nested : Monotone neighbors)
    (k : ℕ) : excess neighbors (range (k + 1)) = (k : ℤ) + 1 - (neighbors k).card := by
  rw [excess, neighborhood_eq_last neighbors nested _ k (mem_range.mpr (Nat.lt_succ_self k))
    (fun j hj => Nat.le_of_lt_succ (mem_range.mp hj)), card_range]
  push_cast
  rfl

/-- Testing the empty selection and all prefixes gives the exact upper-bound
criterion for selections of arbitrary subsets of one collar. -/
theorem excess_le_iff_prefixes (neighbors : ℕ → Finset α) (nested : Monotone neighbors)
    (n : ℕ) (upper : ℤ) :
    (∀ chosen ⊆ range n, excess neighbors chosen ≤ upper) ↔
      (0 ≤ upper ∧ ∀ k < n, (k : ℤ) + 1 - (neighbors k).card ≤ upper) := by
  constructor
  · intro h
    refine ⟨?_, fun k hk => ?_⟩
    · simpa [excess] using h ∅ (empty_subset (range n))
    · rw [← prefix_excess neighbors nested k]
      exact h _ (range_mono (Nat.succ_le_of_lt hk))
  · intro ⟨empty, prefixBound⟩ chosen hchosen
    by_cases h : chosen.Nonempty
    · let k := chosen.max' h
      have hk : k ∈ chosen := max'_mem _ _
      have hkn : k < n := mem_range.mp (hchosen hk)
      have hm : ∀ j ∈ chosen, j ≤ k := fun j hj => le_max' chosen j hj
      have hc : chosen.card ≤ k + 1 := by
        rw [← card_range (k + 1)]
        exact card_le_card (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hm j hj)))
      rw [excess, neighborhood_eq_last neighbors nested chosen k hk hm]
      have hcast : (chosen.card : ℤ) ≤ (k : ℤ) + 1 := by exact_mod_cast hc
      exact (sub_le_sub_right hcast _).trans (prefixBound k hkn)
    · have hzero : chosen = ∅ := by
        by_contra notEmpty
        exact h (nonempty_iff_ne_empty.mpr notEmpty)
      simpa [hzero, excess] using empty

/-- Reserving a set of already counted neighbors keeps the exact prefix test. -/
theorem excess_le_iff_reserved_prefixes (neighbors : ℕ → Finset α)
    (nested : Monotone neighbors) (reserved : Finset α) (n : ℕ) (upper : ℤ) :
    (∀ chosen ⊆ range n, excess (fun j => neighbors j \ reserved) chosen ≤ upper) ↔
      (0 ≤ upper ∧ ∀ k < n, (k : ℤ) + 1 - ((neighbors k \ reserved).card : ℤ) ≤ upper) := by
  apply excess_le_iff_prefixes
  intro a b hab x hx
  simp only [mem_sdiff] at hx ⊢
  exact ⟨nested hab hx.1, hx.2⟩

/-- Apply the unreserved prefix caps to all collars, while charging shared
neighbors only once and crediting the exclusive supply of the outside set. -/
theorem joint_excess_le_exclusive {ι : Type*} (collars : Finset ι)
    (neighbors : ι → ℕ → Finset α) (size : ι → ℕ) (chosen : ι → Finset ℕ)
    (reserved : Finset α) (outside : ℤ) (cap : ι → ℤ)
    (hNested : ∀ i ∈ collars, Monotone (neighbors i))
    (hChosen : ∀ i ∈ collars, chosen i ⊆ range (size i))
    (hCap : ∀ i ∈ collars, 0 ≤ cap i ∧
      ∀ k < size i, (k : ℤ) + 1 - (neighbors i k).card ≤ cap i)
    (hDisjoint : (collars : Set ι).PairwiseDisjoint
      (fun i => (range (size i)).biUnion (neighbors i))) :
    outside - (reserved.card : ℤ) +
      ∑ i ∈ collars, excess (fun j => neighbors i j \ reserved) (chosen i) ≤
      ∑ i ∈ collars, cap i + outside -
        ((reserved \ collars.biUnion (fun i => (range (size i)).biUnion (neighbors i))).card : ℤ) := by
  let total i := (range (size i)).biUnion (neighbors i)
  let picked i := (chosen i).biUnion (neighbors i)
  have contained : ∀ i ∈ collars, picked i ⊆ total i := by
    intro i hi x hx
    obtain ⟨j, hj, hmem⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j, hChosen i hi hj, hmem⟩
  have upper : ∀ i ∈ collars, (chosen i).card - ((picked i).card : ℤ) ≤ cap i := by
    intro i hi
    exact (excess_le_iff_prefixes (neighbors i) (hNested i hi) (size i) (cap i)).2
      (hCap i hi) (chosen i) (hChosen i hi)
  have reserved_union (i : ι) :
      (chosen i).biUnion (fun j => neighbors i j \ reserved) = picked i \ reserved := by
    ext x
    simp only [picked, mem_biUnion, mem_sdiff]
    exact ⟨fun ⟨j, hj, hmem, hfree⟩ => ⟨⟨j, hj, hmem⟩, hfree⟩,
      fun ⟨⟨j, hj, hmem⟩, hfree⟩ => ⟨j, hj, hmem, hfree⟩⟩
  simpa only [excess, reserved_union, total] using
    sum_deficits_le_exclusive collars total picked reserved outside
      (fun i => (chosen i).card) cap hDisjoint contained upper

#print axioms neighborhood_eq_last
#print axioms prefix_excess
#print axioms excess_le_iff_prefixes
#print axioms excess_le_iff_reserved_prefixes
#print axioms joint_excess_le_exclusive

end FVLT.HallCollar
