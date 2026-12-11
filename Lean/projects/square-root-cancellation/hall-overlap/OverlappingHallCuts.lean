import Mathlib

/-! Exact accounting for Hall cuts built from overlapping supply neighborhoods. -/

namespace FVLT.OverlappingHallCuts

open Finset

variable {α ι κ : Type*} [DecidableEq α]

/-- The original cut deficit counts the union of its selected neighbors once. -/
def cutDeficit (J : Finset ι) (U : ι → Finset α) (F : Finset α)
    (outside : ℤ) (P : ι → ℤ) : ℤ :=
  outside + (∑ i ∈ J, P i) - ((F ∪ J.biUnion U).card : ℤ)

theorem cutDeficit_eq_exclusive_outside (J : Finset ι) (U : ι → Finset α)
    (F : Finset α) (outside : ℤ) (P : ι → ℤ) :
    cutDeficit J U F outside P =
      outside - ((F \ J.biUnion U).card : ℤ) +
        ((∑ i ∈ J, P i) - ((J.biUnion U).card : ℤ)) := by
  have h := card_sdiff_add_card_inter F (J.biUnion U)
  have hc := card_union_add_card_inter F (J.biUnion U)
  unfold cutDeficit
  omega

/-- The correction to adding individual deficits includes core overlap and
the overlap with the outside neighbor set. -/
theorem cutDeficit_eq_overlap_charge (J : Finset ι) (U : ι → Finset α)
    (F : Finset α) (outside : ℤ) (P : ι → ℤ) :
    cutDeficit J U F outside P =
      outside - (F.card : ℤ) + (∑ i ∈ J, (P i - ((U i).card : ℤ))) +
        ((∑ i ∈ J, ((U i).card : ℤ)) - ((J.biUnion U).card : ℤ)) +
        ((F ∩ J.biUnion U).card : ℤ) := by
  have hc := card_union_add_card_inter F (J.biUnion U)
  rw [sum_sub_distrib]
  unfold cutDeficit
  omega

variable [DecidableEq κ]

def members (J : Finset ι) (cluster : ι → κ) (c : κ) : Finset ι :=
  J.filter fun i => cluster i = c

theorem biUnion_members (J : Finset ι) (cluster : ι → κ) (U : ι → Finset α) :
    (J.image cluster).biUnion (fun c => (members J cluster c).biUnion U) = J.biUnion U := by
  ext x
  simp only [mem_biUnion, members, mem_filter, mem_image]
  constructor
  · rintro ⟨c, _, i, ⟨hi, _⟩, hx⟩
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨cluster i, ⟨i, hi, rfl⟩, i, ⟨hi, rfl⟩, hx⟩

theorem sum_members (J : Finset ι) (cluster : ι → κ) (P : ι → ℤ) :
    (∑ c ∈ J.image cluster, ∑ i ∈ members J cluster c, P i) = ∑ i ∈ J, P i := by
  exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem cluster hi) P

/-- Any partition that puts intersecting potential neighbor sets together has
disjoint cluster supplies. Connected components of the overlap graph satisfy
the premise. -/
theorem pairwiseDisjoint_clusterSupply (J : Finset ι) (cluster : ι → κ)
    (S : ι → Finset α)
    (hshared : ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ S i, x ∈ S j → cluster i = cluster j) :
    ((J.image cluster : Finset κ) : Set κ).PairwiseDisjoint
      (fun c => (members J cluster c).biUnion S) := by
  intro c _ d _ hcd
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
  obtain ⟨j, hj, hy⟩ := mem_biUnion.mp hy
  obtain ⟨hiJ, hic⟩ := mem_filter.mp hi
  obtain ⟨hjJ, hjd⟩ := mem_filter.mp hj
  exact hcd (hic.symm.trans ((hshared i hiJ j hjJ x hx hy).trans hjd))

/-- Cluster caps apply to the actual selected unions. The outside demand can use
the outside neighbors outside the union of the potential cluster supplies. -/
theorem cutDeficit_le_cluster_caps (J : Finset ι) (cluster : ι → κ)
    (S U : ι → Finset α) (F : Finset α) (outside : ℤ) (P : ι → ℤ) (cap : κ → ℤ)
    (hshared : ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ S i, x ∈ S j → cluster i = cluster j)
    (hUS : ∀ i ∈ J, U i ⊆ S i)
    (hcap : ∀ c ∈ J.image cluster,
      (∑ i ∈ members J cluster c, P i) -
        (((members J cluster c).biUnion U).card : ℤ) ≤ cap c) :
    cutDeficit J U F outside P ≤
      (∑ c ∈ J.image cluster, cap c) + outside - ((F \ J.biUnion S).card : ℤ) := by
  have hdis : ((J.image cluster : Finset κ) : Set κ).PairwiseDisjoint
      (fun c => (members J cluster c).biUnion U) :=
    pairwiseDisjoint_clusterSupply J cluster U
      (fun i hi j hj x hx hy => hshared i hi j hj x (hUS i hi hx) (hUS j hj hy))
  have hcard := card_biUnion hdis
  rw [biUnion_members] at hcard
  have hcardInt : (((J.biUnion U).card : ℕ) : ℤ) =
      ∑ c ∈ J.image cluster, (((members J cluster c).biUnion U).card : ℤ) := by
    exact_mod_cast hcard
  have hsum := sum_le_sum hcap
  rw [sum_sub_distrib, sum_members, ← hcardInt] at hsum
  have hdiff : (F \ J.biUnion S).card ≤ (F \ J.biUnion U).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hxF, hxS⟩ := mem_sdiff.mp hx
    apply mem_sdiff.mpr
    refine ⟨hxF, fun hxU => hxS ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact mem_biUnion.mpr ⟨i, hi, hUS i hi hxi⟩
  rw [cutDeficit_eq_exclusive_outside]
  omega

omit [DecidableEq α] in
/-- Expanded hulls with a gap greater than four radii share no shell center. -/
theorem same_cluster_of_shared_center (J : Finset ι) (cluster : ι → κ)
    (S : ι → Finset α) (center : α → ℝ) (left right : κ → ℝ) (ρ : ℝ)
    (hhull : ∀ i ∈ J, ∀ x ∈ S i,
      left (cluster i) - 2 * ρ ≤ center x ∧ center x ≤ right (cluster i) + 2 * ρ)
    (hgap : ∀ c ∈ J.image cluster, ∀ d ∈ J.image cluster, c ≠ d →
      right c + 4 * ρ < left d ∨ right d + 4 * ρ < left c) :
    ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ S i, x ∈ S j → cluster i = cluster j := by
  intro i hi j hj x hxi hxj
  by_contra hne
  obtain ⟨hil, hir⟩ := hhull i hi x hxi
  obtain ⟨hjl, hjr⟩ := hhull j hj x hxj
  rcases hgap (cluster i) (mem_image_of_mem cluster hi)
    (cluster j) (mem_image_of_mem cluster hj) hne with h | h <;> linarith

variable {δ : Type*} [DecidableEq δ]

/-- A graph cut built from disjoint demand rows and an outside demand set.
The graph can encode rank compatibility and a distance threshold in its
neighbor function; neither condition changes the accounting. -/
theorem graphCutDeficit_eq (J : Finset ι) (A : ι → Finset δ) (outside : Finset δ)
    (neighbor : δ → Finset α)
    (hA : (J : Set ι).PairwiseDisjoint A) (houtside : Disjoint outside (J.biUnion A)) :
    (((outside ∪ J.biUnion A).card : ℕ) : ℤ) -
        ((((outside ∪ J.biUnion A).biUnion neighbor).card : ℕ) : ℤ) =
      cutDeficit J (fun i => (A i).biUnion neighbor) (outside.biUnion neighbor)
        outside.card (fun i => (A i).card) := by
  have hD : (outside ∪ J.biUnion A).card = outside.card + ∑ i ∈ J, (A i).card := by
    rw [card_union_of_disjoint houtside, card_biUnion hA]
  have hN :
      (outside ∪ J.biUnion A).biUnion neighbor =
        outside.biUnion neighbor ∪ J.biUnion (fun i => (A i).biUnion neighbor) := by
    ext x
    simp only [mem_biUnion, mem_union]
    constructor
    · rintro ⟨q, hq | ⟨i, hi, hq⟩, hx⟩
      · exact Or.inl ⟨q, hq, hx⟩
      · exact Or.inr ⟨i, hi, q, hq, hx⟩
    · rintro (⟨q, hq, hx⟩ | ⟨i, hi, q, hq, hx⟩)
      · exact ⟨q, Or.inl hq, hx⟩
      · exact ⟨q, Or.inr ⟨i, hi, hq⟩, hx⟩
  simp only [cutDeficit, hD, hN, Nat.cast_add, Nat.cast_sum]

omit [DecidableEq κ] [DecidableEq δ] in
/-- A common allowance for every Hall cut is equivalent to an injective
assignment to actual neighbors or to one of the allowance's distinct slots. -/
theorem all_cut_caps_iff_assignment (neighbor : δ → Finset α) (k : ℕ) :
    (∀ Q : Finset δ, Q.card ≤ (Q.biUnion neighbor).card + k) ↔
      ∃ f : δ → α ⊕ Fin k, Function.Injective f ∧
        ∀ x, f x ∈ (neighbor x).disjSum (univ : Finset (Fin k)) := by
  let enlarged := fun x : δ => (neighbor x).disjSum (univ : Finset (Fin k))
  have hunion (Q : Finset δ) (hQ : Q.Nonempty) :
      Q.biUnion enlarged = (Q.biUnion neighbor).disjSum (univ : Finset (Fin k)) := by
    ext x
    cases x with
    | inl a => simp [enlarged, mem_biUnion]
    | inr j => simpa [enlarged, mem_biUnion] using Finset.nonempty_def.mp hQ
  change _ ↔ ∃ f : δ → α ⊕ Fin k, Function.Injective f ∧ ∀ x, f x ∈ enlarged x
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective enlarged]
  constructor <;> intro h Q <;> by_cases hQ : Q.Nonempty
  · simpa only [hunion Q hQ, card_disjSum, card_univ, Fintype.card_fin] using h Q
  · simp [Finset.not_nonempty_iff_eq_empty.mp hQ]
  · simpa only [hunion Q hQ, card_disjSum, card_univ, Fintype.card_fin] using h Q
  · simp [Finset.not_nonempty_iff_eq_empty.mp hQ]

/-- Two nonnegative bounds for the deficits of a common matching give a
signed bound with the original boundary term. -/
theorem abs_signed_shell_le (P N matched : ℕ) (boundary K : ℤ)
    (hp : matched ≤ P) (hn : matched ≤ N)
    (hplus : (P : ℤ) - matched ≤ K) (hminus : (N : ℤ) - matched ≤ K)
    (hb : |boundary| ≤ 2) :
    |2 * ((P : ℤ) - N) + boundary| ≤ 2 * K + 2 := by
  rw [abs_le] at hb ⊢
  omega

#print axioms cutDeficit_eq_exclusive_outside
#print axioms cutDeficit_eq_overlap_charge
#print axioms pairwiseDisjoint_clusterSupply
#print axioms cutDeficit_le_cluster_caps
#print axioms same_cluster_of_shared_center
#print axioms graphCutDeficit_eq
#print axioms all_cut_caps_iff_assignment
#print axioms abs_signed_shell_le

end FVLT.OverlappingHallCuts
