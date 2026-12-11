import CollarPrefix
import OverlappingHallCuts

/-! The exact collar maximum and its composition with separated core clusters. -/

namespace FVLT.HallClusterCollar

open Finset
open scoped BigOperators
open HallCollar OverlappingHallCuts

variable {α ι κ ε : Type*} [DecidableEq α]

def prefixCap (N : ℕ → Finset α) (size : ℕ) : ℤ :=
  (insert 0 ((range size).image fun k : ℕ => (k : ℤ) + 1 - (N k).card)).max' (by simp)

omit [DecidableEq α] in
theorem prefixCap_bounds (N : ℕ → Finset α) (n : ℕ) :
    0 ≤ prefixCap N n ∧ ∀ k < n, (k : ℤ) + 1 - (N k).card ≤ prefixCap N n := by
  refine ⟨le_max' _ _ (by simp), fun k hk => le_max' _ _ ?_⟩
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hk))

theorem prefixCap_attained (N : ℕ → Finset α) (nested : Monotone N) (n : ℕ) :
    ∃ A ⊆ range n, excess N A = prefixCap N n := by
  have h := max'_mem (insert 0 ((range n).image fun k : ℕ => (k : ℤ) + 1 - (N k).card))
    (by simp : (insert 0 ((range n).image fun k : ℕ => (k : ℤ) + 1 - (N k).card)).Nonempty)
  change prefixCap N n ∈ _ at h
  rcases mem_insert.mp h with hz | h
  · exact ⟨∅, empty_subset _, by simp [excess, hz]⟩
  · obtain ⟨k, hk, heq⟩ := mem_image.mp h
    exact ⟨range (k + 1), range_mono (mem_range.mp hk), (prefix_excess N nested k).trans heq⟩

def collarSupply (N : ε → ℕ → Finset α) (size : ε → ℕ) (e : ε) : Finset α :=
  (range (size e)).biUnion (N e)

def reservedCap (N : ℕ → Finset α) (n : ℕ) (F : Finset α) : ℤ :=
  prefixCap (fun k => N k \ F) n

theorem exact_reserved_maximum (E : Finset ε) (N : ε → ℕ → Finset α) (size : ε → ℕ)
    (F : Finset α) (t : ℤ) (hn : ∀ e ∈ E, Monotone (N e)) :
    IsGreatest
      {z : ℤ | ∃ chosen : ε → Finset ℕ, (∀ e ∈ E, chosen e ⊆ range (size e)) ∧
        z = t - (F.card : ℤ) + ∑ e ∈ E, excess (fun k => N e k \ F) (chosen e)}
      (t - (F.card : ℤ) + ∑ e ∈ E, reservedCap (N e) (size e) F) := by
  classical
  have hm e (he : e ∈ E) : Monotone (fun k => N e k \ F) :=
    fun _ _ hab _ hx => mem_sdiff.mpr ⟨hn e he hab (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hatt e (he : e ∈ E) := prefixCap_attained _ (hm e he) (size e)
  choose chosen hchosen heq using hatt
  let picked e := if he : e ∈ E then chosen e he else ∅
  constructor
  · refine ⟨picked, fun e he => ?_, ?_⟩
    · simpa [picked, he] using hchosen e he
    · congr 1
      apply sum_congr rfl
      intro e he
      simp [picked, he, heq, reservedCap]
  · intro z hz
    obtain ⟨A, hA, rfl⟩ := hz
    apply add_le_add_right
    apply sum_le_sum
    intro e he
    exact (excess_le_iff_prefixes _ (hm e he) _ _).mpr
      (prefixCap_bounds _ _) _ (hA e he)

/-- The finite inequality for the maximized collars, rather than arbitrary supplied caps. -/
theorem reserved_maximum_le_exclusive (E : Finset ε) (N : ε → ℕ → Finset α)
    (size : ε → ℕ) (F : Finset α) (t : ℤ) (hn : ∀ e ∈ E, Monotone (N e))
    (hd : (E : Set ε).PairwiseDisjoint (collarSupply N size)) :
    t - (F.card : ℤ) + ∑ e ∈ E, reservedCap (N e) (size e) F ≤
      (∑ e ∈ E, prefixCap (N e) (size e)) + t -
        ((F \ E.biUnion (collarSupply N size)).card : ℤ) := by
  obtain ⟨chosen, hc, heq⟩ := (exact_reserved_maximum E N size F t hn).1
  rw [heq]
  exact joint_excess_le_exclusive E N size chosen F t
    (fun e => prefixCap (N e) (size e)) hn hc
    (fun e _ => prefixCap_bounds _ _) hd

/-- The slack is the baseline deficit lost at a reserved maximizer plus
the shared supply omitted by that maximizer. -/
theorem prefix_slack_eq (N : ℕ → Finset α) (n : ℕ) (F : Finset α) (hn : Monotone N) :
    ∃ A ⊆ range n,
      prefixCap N n + ((F ∩ (range n).biUnion N).card : ℤ) - reservedCap N n F =
        prefixCap N n - excess N A +
          (((F ∩ (range n).biUnion N) \ A.biUnion N).card : ℤ) := by
  have hmono : Monotone (fun k => N k \ F) :=
    fun _ _ hab _ hx => mem_sdiff.mpr ⟨hn hab (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  obtain ⟨A, hA, hmax⟩ := prefixCap_attained _ hmono n
  refine ⟨A, hA, ?_⟩
  let U := A.biUnion N
  let S := (range n).biUnion N
  have hus : U ⊆ S := biUnion_subset_biUnion_of_subset_left N hA
  have hdiff : A.biUnion (fun k => N k \ F) = U \ F := by
    ext x
    simp only [U, mem_biUnion, mem_sdiff]
    exact ⟨fun ⟨k, hk, hx, hf⟩ => ⟨⟨k, hk, hx⟩, hf⟩,
      fun ⟨⟨k, hk, hx⟩, hf⟩ => ⟨k, hk, hx, hf⟩⟩
  have hinter : (F ∩ S) ∩ U = U ∩ F := by
    ext x
    simp only [mem_inter]
    exact ⟨fun ⟨⟨hf, _⟩, hu⟩ => ⟨hu, hf⟩, fun ⟨hu, hf⟩ => ⟨⟨hf, hus hu⟩, hu⟩⟩
  have h1 := card_sdiff_add_card_inter U F
  have h2 := card_sdiff_add_card_inter (F ∩ S) U
  rw [hinter] at h2
  rw [← show excess (fun k => N k \ F) A = reservedCap N n F from hmax, excess, hdiff]
  change prefixCap N n + ((F ∩ S).card : ℤ) - ((A.card : ℤ) - ((U \ F).card : ℤ)) =
    prefixCap N n - ((A.card : ℤ) - (U.card : ℤ)) + (((F ∩ S) \ U).card : ℤ)
  omega

private theorem card_union_exclusive (F G : Finset α) :
    ((F ∪ G).card : ℤ) = (F.card : ℤ) + ((G \ F).card : ℤ) := by
  have hu := card_union_add_card_inter F G
  have hg := card_sdiff_add_card_inter G F
  rw [inter_comm G F] at hg
  omega

/-- The overlap loss from excluding all potential core supply is permitted
before applying the collar bound. Deep neighbors are credited only if
outside both the other-rank supply and the entire collar pool. -/
theorem clustered_cut_le_collar_and_deep [DecidableEq κ]
    (J : Finset ι) (cluster : ι → κ) (S U : ι → Finset α)
    (F : Finset α) (outside : ℤ) (P : ι → ℤ) (cap : κ → ℤ)
    (center : α → ℝ) (left right : κ → ℝ) (R : ℝ)
    (hhull : ∀ i ∈ J, ∀ x ∈ S i,
      left (cluster i) - 2 * R ≤ center x ∧ center x ≤ right (cluster i) + 2 * R)
    (hgap : ∀ c ∈ J.image cluster, ∀ d ∈ J.image cluster, c ≠ d →
      right c + 4 * R < left d ∨ right d + 4 * R < left c)
    (hUS : ∀ i ∈ J, U i ⊆ S i)
    (hcap : ∀ c ∈ J.image cluster,
      (∑ i ∈ members J cluster c, P i) -
        (((members J cluster c).biUnion U).card : ℤ) ≤ cap c)
    (E : Finset ε) (N : ε → ℕ → Finset α) (size : ε → ℕ) (A : ε → Finset ℕ)
    (other deep : Finset α) (t d : ℤ)
    (hn : ∀ e ∈ E, Monotone (N e)) (ha : ∀ e ∈ E, A e ⊆ range (size e))
    (hd : (E : Set ε).PairwiseDisjoint (collarSupply N size))
    (hout : outside = t + d + ∑ e ∈ E, ((A e).card : ℤ))
    (hfresh : (other ∪ E.biUnion (fun e => (A e).biUnion (N e))) ∪ deep ⊆ F \ J.biUnion S) :
    cutDeficit J U F outside P ≤
      (∑ c ∈ J.image cluster, cap c) + (∑ e ∈ E, prefixCap (N e) (size e)) +
      (t - ((other \ E.biUnion (collarSupply N size)).card : ℤ)) +
      (d - ((deep \ (other ∪ E.biUnion (collarSupply N size))).card : ℤ)) := by
  let picked e := (A e).biUnion (N e)
  let pool := E.biUnion (collarSupply N size)
  let paid := other ∪ E.biUnion picked
  have hp e (he : e ∈ E) : picked e ⊆ collarSupply N size e :=
    biUnion_subset_biUnion_of_subset_left (N e) (ha e he)
  have hpaid : paid ⊆ other ∪ pool := by
    intro x hx
    rcases mem_union.mp hx with hother | hpicked
    · exact mem_union.mpr (Or.inl hother)
    · obtain ⟨e, he, hs⟩ := mem_biUnion.mp hpicked
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨e, he, hp e he hs⟩))
  have hcardDeep : (deep \ (other ∪ pool)).card ≤ (deep \ paid).card :=
    card_le_card (sdiff_subset_sdiff Subset.rfl hpaid)
  have hpart : other ∪ E.biUnion picked = other ∪ E.biUnion (fun e => picked e \ other) := by
    ext x
    simp only [mem_union, mem_biUnion, mem_sdiff]
    constructor
    · rintro (hx | ⟨e, he, hx⟩)
      · exact Or.inl hx
      · by_cases ho : x ∈ other
        · exact Or.inl ho
        · exact Or.inr ⟨e, he, hx, ho⟩
    · rintro (hx | ⟨e, he, hx, _⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨e, he, hx⟩
  have hdis : (E : Set ε).PairwiseDisjoint (fun e => picked e \ other) :=
    fun i hi j hj hij => (hd hi hj hij).mono (sdiff_subset.trans (hp i hi))
      (sdiff_subset.trans (hp j hj))
  have hexcluded : Disjoint other (E.biUnion (fun e => picked e \ other)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨e, _, he⟩ := mem_biUnion.mp hx'
    exact (mem_sdiff.mp he).2 hx
  have hpaidCard : (paid.card : ℤ) = (other.card : ℤ) +
      ∑ e ∈ E, (((picked e \ other).card : ℕ) : ℤ) := by
    unfold paid
    rw [hpart, card_union_of_disjoint hexcluded, card_biUnion hdis, Nat.cast_add, Nat.cast_sum]
  have hcollar := sum_deficits_le_exclusive E (collarSupply N size) picked other t
    (fun e => (A e).card) (fun e => prefixCap (N e) (size e)) hd hp
    (fun e he => (excess_le_iff_prefixes _ (hn e he) _ _).mpr (prefixCap_bounds _ _) _ (ha e he))
  rw [sum_sub_distrib] at hcollar
  have hwhole := cutDeficit_le_cluster_caps J cluster S U F outside P cap
    (same_cluster_of_shared_center J cluster S center left right R hhull hgap) hUS hcap
  have hfreshCard := card_le_card hfresh
  change (paid ∪ deep).card ≤ _ at hfreshCard
  have hdeep := card_union_exclusive paid deep
  change _ ≤ _ + t - ((other \ pool).card : ℤ) at hcollar
  change _ ≤ _ + _ + (t - ((other \ pool).card : ℤ)) +
    (d - ((deep \ (other ∪ pool)).card : ℤ))
  omega

#print axioms exact_reserved_maximum
#print axioms reserved_maximum_le_exclusive
#print axioms prefix_slack_eq
#print axioms clustered_cut_le_collar_and_deep

end FVLT.HallClusterCollar
