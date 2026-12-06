import Mathlib

namespace FVLT.HallCollar

open scoped BigOperators

variable {α ι : Type*} [DecidableEq α]

/-- Removing shared neighbors can only increase a candidate's deficit by
the number of shared neighbors in its whole supply pool. -/
theorem deficit_sdiff_le (P : ℤ) {U S : Finset α} (F : Finset α)
    (hUS : U ⊆ S) :
    P - ((U \ F).card : ℤ) ≤ (P - (U.card : ℤ)) + ((F ∩ S).card : ℤ) := by
  have hsplit := Finset.card_sdiff_add_card_inter U F
  have hshared : (U ∩ F).card ≤ (F ∩ S).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxU, hxF⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hxF, hUS hxU⟩
  omega

/-- Charge the shared neighbors of pairwise disjoint pools once, and use
the remaining neighbors to pay against the outside demand. The caps may
be any upper bounds for the original candidate deficits. -/
theorem sum_deficits_le_exclusive (J : Finset ι) (S U : ι → Finset α)
    (F : Finset α) (outside : ℤ) (P cap : ι → ℤ)
    (hdisjoint : (J : Set ι).PairwiseDisjoint S)
    (hUS : ∀ i ∈ J, U i ⊆ S i)
    (hcap : ∀ i ∈ J, P i - ((U i).card : ℤ) ≤ cap i) :
    outside - (F.card : ℤ) + ∑ i ∈ J, (P i - (((U i) \ F).card : ℤ)) ≤
      ∑ i ∈ J, cap i + outside - ((F \ J.biUnion S).card : ℤ) := by
  have hsum :
      (∑ i ∈ J, (P i - (((U i) \ F).card : ℤ))) ≤
      ∑ i ∈ J, (cap i + ((F ∩ S i).card : ℤ)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact (deficit_sdiff_le (P i) F (hUS i hi)).trans
      (add_le_add (hcap i hi) le_rfl)
  rw [Finset.sum_add_distrib] at hsum
  have hdisjointInter : (J : Set ι).PairwiseDisjoint (fun i ↦ F ∩ S i) := by
    intro i hi j hj hij
    exact (hdisjoint hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hcard := Finset.card_biUnion hdisjointInter
  rw [← Finset.inter_biUnion] at hcard
  have hshared :
      ((F ∩ J.biUnion S).card : ℤ) = ∑ i ∈ J, ((F ∩ S i).card : ℤ) := by
    exact_mod_cast hcard
  have hsplit := Finset.card_sdiff_add_card_inter F (J.biUnion S)
  omega

#print axioms deficit_sdiff_le
#print axioms sum_deficits_le_exclusive

end FVLT.HallCollar
