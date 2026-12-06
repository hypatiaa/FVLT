import Std

/-!
# Rank-shell transport under the reverse rank-10 exchange

The two sides list positive and negative two-unit shells. The edge predicate
uses the original primitive ranks and a common cutoff and distance condition.
The theorems apply to any supplied matching and cover. The numerical examples
only check the reported counts; the Scout programs verify the arithmetic graph
and the large matching and Hall witnesses.
-/

namespace FVLT.Policy3Hall

def policy2Rank (p n : Nat) : Prop :=
  p = n ∨ (p = 4 ∧ (n = 2 ∨ n = 6)) ∨ (p = 8 ∧ (n = 6 ∨ n = 10))

def policy3Rank (p n : Nat) : Prop :=
  policy2Rank p n ∨ (p = 10 ∧ n = 8)

def policy2Edge {P N : Type} (pRank : P → Nat) (nRank : N → Nat)
    (eligible : P → N → Prop) (p : P) (n : N) : Prop :=
  eligible p n ∧ policy2Rank (pRank p) (nRank n)

def policy3Edge {P N : Type} (pRank : P → Nat) (nRank : N → Nat)
    (eligible : P → N → Prop) (p : P) (n : N) : Prop :=
  eligible p n ∧ policy3Rank (pRank p) (nRank n)

theorem policy2Edge_subset_policy3Edge {P N : Type} (pRank : P → Nat)
    (nRank : N → Nat) (eligible : P → N → Prop) {p : P} {n : N}
    (h : policy2Edge pRank nRank eligible p n) :
    policy3Edge pRank nRank eligible p n :=
  ⟨h.1, Or.inl h.2⟩

theorem policy3Edge_iff_old_or_reverse {P N : Type} (pRank : P → Nat)
    (nRank : N → Nat) (eligible : P → N → Prop) (p : P) (n : N) :
    policy3Edge pRank nRank eligible p n ↔
      policy2Edge pRank nRank eligible p n ∨
        (eligible p n ∧ pRank p = 10 ∧ nRank n = 8) := by
  simp only [policy3Edge, policy3Rank, policy2Edge, and_or_left]

structure IsMatching {P N : Type} (edge : P → N → Prop) (pairs : List (P × N)) : Prop where
  legal : ∀ pair ∈ pairs, edge pair.1 pair.2
  disjoint : pairs.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2)

theorem IsMatching.mono {P N : Type} {before after : P → N → Prop}
    {pairs : List (P × N)} (matching : IsMatching before pairs)
    (included : ∀ p n, before p n → after p n) : IsMatching after pairs :=
  ⟨fun pair hp => included pair.1 pair.2 (matching.legal pair hp), matching.disjoint⟩

/-- Each vertex has weight two. The boundary weight is kept fixed under edge addition. -/
def residual (pos neg boundary matched : Nat) : Nat :=
  2 * (pos + neg - 2 * matched) + boundary

def TransportPass {P N : Type} (edge : P → N → Prop)
    (pos neg boundary budget : Nat) : Prop :=
  ∃ pairs, IsMatching edge pairs ∧ residual pos neg boundary pairs.length ≤ budget

theorem policy3_inherits_policy2_pass {P N : Type} (pRank : P → Nat)
    (nRank : N → Nat) (eligible : P → N → Prop) {pos neg boundary budget : Nat}
    (pass : TransportPass (policy2Edge pRank nRank eligible) pos neg boundary budget) :
    TransportPass (policy3Edge pRank nRank eligible) pos neg boundary budget := by
  obtain ⟨pairs, matching, bound⟩ := pass
  exact ⟨pairs, matching.mono (fun _ _ => policy2Edge_subset_policy3Edge pRank nRank eligible),
    bound⟩

theorem residual_antitone {pos neg boundary oldMatches newMatches : Nat}
    (h : oldMatches ≤ newMatches) :
    residual pos neg boundary newMatches ≤ residual pos neg boundary oldMatches := by
  unfold residual
  omega

def IsCover {P N : Type} (edge : P → N → Prop) (cover : List (P ⊕ N)) : Prop :=
  ∀ p n, edge p n → Sum.inl p ∈ cover ∨ Sum.inr n ∈ cover

/-- A Hall subset gives a vertex cover from its positive complement and negative neighbors. -/
theorem cover_of_hall_subset {P N : Type} {edge : P → N → Prop} (inSubset : P → Prop)
    (complement : List P) (neighbors : List N)
    (out_mem : ∀ p, ¬ inSubset p → p ∈ complement)
    (neighbor_mem : ∀ p n, inSubset p → edge p n → n ∈ neighbors) :
    IsCover edge (complement.map Sum.inl ++ neighbors.map Sum.inr) := by
  intro p n legal
  by_cases h : inSubset p
  · exact Or.inr (List.mem_append_right _ (List.mem_map_of_mem (neighbor_mem p n h legal)))
  · exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem (out_mem p h)))

/-- Distinct edges of a matching use distinct selected cover vertices. -/
theorem matching_length_le_cover_length {P N : Type} [DecidableEq P] [DecidableEq N]
    {edge : P → N → Prop} {pairs : List (P × N)} {cover : List (P ⊕ N)}
    (matching : IsMatching edge pairs) (covers : IsCover edge cover) :
    pairs.length ≤ cover.length := by
  let select (pair : P × N) : P ⊕ N :=
    if Sum.inl pair.1 ∈ cover then Sum.inl pair.1 else Sum.inr pair.2
  have nodup : (pairs.map select).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply matching.disjoint.imp
    intro a b distinct
    dsimp only [select]
    split <;> split <;> simp_all
  have contained : pairs.map select ⊆ cover := by
    intro vertex h
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp h
    dsimp only [select]
    split
    · assumption
    · exact (covers _ _ (matching.legal _ hp)).resolve_left ‹_›
  simpa using nodup.length_le_of_subset contained

/-- Equal matching and cover cardinalities certify minimal unmatched weight. -/
theorem optimal_residual_of_matching_and_cover {P N : Type} [DecidableEq P] [DecidableEq N]
    {edge : P → N → Prop} {witness other : List (P × N)} {cover : List (P ⊕ N)}
    {pos neg boundary : Nat} (witnessMatching : IsMatching edge witness)
    (otherMatching : IsMatching edge other) (covers : IsCover edge cover)
    (equalSize : witness.length = cover.length) :
    IsMatching edge witness ∧
      residual pos neg boundary witness.length ≤ residual pos neg boundary other.length :=
  ⟨witnessMatching,
    residual_antitone (equalSize ▸ (matching_length_le_cover_length otherMatching covers))⟩

/-- The independently checked Hall deficiency for an optimum is the number of unmatched positives. -/
theorem int_residual_eq_deficiency {pos neg boundary matched deficiency : Nat}
    (hp : matched ≤ pos) (hn : matched ≤ neg) (hδ : deficiency = pos - matched) :
    (residual pos neg boundary matched : Int) =
      2 * ((neg : Int) - pos) + 4 * (deficiency : Int) + boundary := by
  unfold residual
  omega

/-- A signed band split into these shells and its boundary obeys the absolute residual bound. -/
theorem signed_band_natAbs_le_residual {pos neg matched : Nat} (signedBoundary : Int)
    (hp : matched ≤ pos) (hn : matched ≤ neg) :
    (2 * ((pos : Int) - neg) + signedBoundary).natAbs ≤
      residual pos neg signedBoundary.natAbs matched := by
  refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
  have countBound :
      (2 * ((pos : Int) - neg)).natAbs ≤ 2 * (pos + neg - 2 * matched) := by
    by_cases signs : neg ≤ pos
    · have h : 0 ≤ 2 * ((pos : Int) - neg) := by omega
      have hAbs := Int.natAbs_of_nonneg h
      omega
    · have h : 2 * ((pos : Int) - neg) ≤ 0 := by omega
      have hAbs := Int.ofNat_natAbs_of_nonpos h
      omega
  exact Nat.add_le_add_right countBound _

-- Arithmetic consequences of the reported counts, conditional on the external graph witnesses.
theorem first_landmark_count_arithmetic :
    residual 3414574 3417205 2 3412537 = 13412 ∧
    residual 3414574 3417205 2 3412919 = 11884 ∧
    3414574 - 3412919 = 1655 ∧ 11884 + 1526 = 13410 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem second_landmark_count_arithmetic :
    residual 3830796 3830499 2 3827041 = 14428 ∧
    residual 3830796 3830499 2 3827367 = 13124 ∧
    3830796 - 3827367 = 3429 ∧ 13124 + 1077 = 14201 :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms policy2Edge_subset_policy3Edge
#print axioms policy3Edge_iff_old_or_reverse
#print axioms policy3_inherits_policy2_pass
#print axioms cover_of_hall_subset
#print axioms matching_length_le_cover_length
#print axioms optimal_residual_of_matching_and_cover
#print axioms int_residual_eq_deficiency
#print axioms signed_band_natAbs_le_residual
#print axioms first_landmark_count_arithmetic
#print axioms second_landmark_count_arithmetic

end FVLT.Policy3Hall
