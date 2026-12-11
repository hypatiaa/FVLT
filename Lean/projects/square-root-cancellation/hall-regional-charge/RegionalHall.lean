import Policy3BandHall

/-! Signed denominator intervals and the total regional Hall correction. -/

namespace FVLT.RegionalHall

open Finset Policy3BandHall
open scoped BigOperators

local notation "μ" => ArithmeticFunction.moebius

def body (X : ℕ) : List ℕ := (band X).drop (prefixOffset X)

def kept (u v n : ℕ) : Bool := decide (u ≤ n ∧ n ≤ v)

def intervalSum (u v : ℕ) : ℤ := ∑ n ∈ (Icc u v).filter (fun n => n.Coprime 6), μ n

private theorem pair_entries {qs : List ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs qs) :
    p.1 ∈ qs ∧ p.2 ∈ qs := by
  match qs with
  | [] => simp [pairs] at hp
  | [_] => simp [pairs] at hp
  | q :: r :: tail =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp
    · obtain ⟨h₁, h₂⟩ := pair_entries h
      exact ⟨by simp [h₁], by simp [h₂]⟩

private theorem pair_separation (qs : List ℕ) (hs : qs.Pairwise (· < ·)) :
    ∀ p ∈ pairs qs, ∀ w ∈ pairs qs, p = w ∨ p.2 < w.1 ∨ w.2 < p.1 := by
  intro p hp w hw
  match qs with
  | [] => simp [pairs] at hp
  | [_] => simp [pairs] at hp
  | q :: r :: tail =>
    obtain ⟨hq, hrs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hr, ht⟩ := List.pairwise_cons.mp hrs
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hr _ (pair_entries hw).1))
    · exact Or.inr (Or.inr (hr _ (pair_entries hp).1))
    · exact pair_separation tail ht p hp w hw

private theorem remainder_entry (qs : List ℕ) {n : ℕ} (hn : n ∈ remainder qs) : n ∈ qs := by
  match qs with
  | [] => exact hn
  | [_] => exact hn
  | _ :: _ :: rest =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (remainder_entry rest hn))

private theorem pair_order (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (p : ℕ × ℕ) (hp : p ∈ pairs qs) : p.1 < p.2 := by
  match qs with
  | [] => simp [pairs] at hp
  | [_] => simp [pairs] at hp
  | q :: r :: tail =>
    obtain ⟨hq, hrt⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hq _ (by simp)
    · exact pair_order tail (List.pairwise_cons.mp hrt).2 p hp

private theorem remainder_after (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (p : ℕ × ℕ) (hp : p ∈ pairs qs) {n : ℕ} (hn : n ∈ remainder qs) : p.2 < n := by
  match qs with
  | [] => simp [pairs] at hp
  | [_] => simp [pairs] at hp
  | q :: r :: tail =>
    obtain ⟨hr, ht⟩ := List.pairwise_cons.mp (List.pairwise_cons.mp hs).2
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr _ (remainder_entry tail hn)
    · exact remainder_after tail ht p hp hn

private theorem signed_filtered_pairs (qs : List ℕ) (f : ℕ → Bool)
    (hs : ∀ n ∈ qs, μ n = 1 ∨ μ n = -1)
    (hp : ∀ p ∈ pairs qs, f p.1 = f p.2)
    (hr : ∀ n ∈ remainder qs, f n = false) :
    signedSum (qs.filter f) = 2 *
      ((((ofSign qs 1).filter fun p => f p.1).length : ℤ) -
        ((ofSign qs (-1)).filter fun p => f p.1).length) := by
  match qs with
  | [] => simp [signedSum, ofSign, pairs]
  | [q] => simp [signedSum, ofSign, pairs, hr q (by simp [remainder])]
  | q :: r :: tail =>
    have hq := hs q (by simp)
    have ht := signed_filtered_pairs tail f (fun n hn => hs n (by simp [hn]))
      (fun p hy => hp p (by simp [pairs, hy])) (fun n hn => hr n (by exact hn))
    have hqr : f q = f r := hp (q,r) (by simp [pairs])
    rcases hq with hq | hq <;> rcases hs r (by simp) with hr' | hr' <;>
      cases hf : f r <;> simp [signedSum, ofSign, pairs, hq, hr', hf, hqr] at ht ⊢ <;> omega

private theorem band_order (X : ℕ) : (band X).Pairwise (· < ·) := by
  have h := (activeBand X).pairwise_sort (· ≤ ·)
  have hd := (activeBand X).sort_nodup (· ≤ ·)
  have hn : (band X).Pairwise (· ≠ ·) := hd
  exact (h.and hn).imp (fun hp => lt_of_le_of_ne hp.1 hp.2)

private theorem body_order (X : ℕ) : (body X).Pairwise (· < ·) :=
  (band_order X).sublist (List.drop_sublist _ _)

private theorem body_in_band {X n : ℕ} (h : n ∈ body X) : n ∈ band X :=
  List.mem_of_mem_drop h

private theorem active_of_body {X n : ℕ} (h : n ∈ body X) : n ∈ activeBand X :=
  (mem_sort _).mp (body_in_band h)

private theorem active_pos {X n : ℕ} (h : n ∈ body X) : 0 < n := by
  have hn := (mem_Ioc.mp (mem_filter.mp (active_of_body h)).1).1
  omega

private theorem band_interval_eq (X : ℕ) {p w : ℕ × ℕ} (hp : p ∈ pairs (body X))
    (hw : w ∈ pairs (body X)) :
    intervalSum p.1 w.2 = signedSum ((body X).filter (kept p.1 w.2)) := by
  have hs : ((band X).take (prefixOffset X) ++ body X).Pairwise (· < ·) := by
    simpa [body] using band_order X
  have hn : ((band X).take (prefixOffset X)).filter (kept p.1 w.2) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro n hn hy
    have hlt := (List.pairwise_append.mp hs).2.2 n hn p.1 (pair_entries hp).1
    have hle : p.1 ≤ n := (of_decide_eq_true hy).1
    omega
  have he : (band X).filter (kept p.1 w.2) = (body X).filter (kept p.1 w.2) := by
    conv_lhs => rw [← List.take_append_drop (prefixOffset X) (band X)]
    rw [List.filter_append]
    simpa [body] using congrArg (· ++ List.filter (kept p.1 w.2) (body X)) hn
  rw [← he]
  have hsum : signedSum ((band X).filter (kept p.1 w.2)) =
      ∑ n ∈ (activeBand X).filter (fun n => p.1 ≤ n ∧ n ≤ w.2), μ n := by
    change (Multiset.map μ (↑((band X).filter (kept p.1 w.2)) : Multiset ℕ)).sum =
      (Multiset.map μ ((activeBand X).filter (fun n => p.1 ≤ n ∧ n ≤ w.2)).val).sum
    unfold kept
    rw [← Multiset.filter_coe (p := fun n => p.1 ≤ n ∧ n ≤ w.2) (band X)]
    rw [band, Finset.sort_eq, Finset.filter_val]
  rw [hsum]
  have hu := (mem_filter.mp (active_of_body (pair_entries hp).1)).1
  have hv := (mem_filter.mp (active_of_body (pair_entries hw).2)).1
  have heq : (activeBand X).filter (fun n => p.1 ≤ n ∧ n ≤ w.2) =
      ((Icc p.1 w.2).filter (fun n => n.Coprime 6)).filter (fun n => μ n ≠ 0) := by
    ext n
    simp only [activeBand, mem_filter, mem_Ioc, mem_Icc] at hu hv ⊢
    constructor
    · rintro ⟨⟨_, hc, hm⟩, hb⟩
      exact ⟨⟨hb, hc⟩, hm⟩
    · rintro ⟨⟨hb, hc⟩, hm⟩
      exact ⟨⟨⟨by omega, by omega⟩, hc, hm⟩, hb⟩
  rw [heq, sum_filter]
  unfold intervalSum
  exact sum_congr rfl (fun n _ => by by_cases h : μ n = 0 <;> simp [h])

/-- A hull starts at the first entry of an actual pair and ends at a last entry. -/
structure Hull (X : ℕ) where
  first : ℕ × ℕ
  last : ℕ × ℕ
  first_mem : first ∈ pairs (body X)
  last_mem : last ∈ pairs (body X)
  ordered : first.1 ≤ last.2

def Hull.interval {X : ℕ} (h : Hull X) : Finset ℕ :=
  (Icc h.first.1 h.last.2).filter (fun n => n.Coprime 6)

theorem signed_hull_lists {X : ℕ} (h : Hull X) :
    intervalSum h.first.1 h.last.2 = 2 *
      ((((positives X).filter fun p => kept h.first.1 h.last.2 p.1).length : ℤ) -
        ((negatives X).filter fun p => kept h.first.1 h.last.2 p.1).length) := by
  rw [band_interval_eq X h.first_mem h.last_mem]
  refine signed_filtered_pairs (body X) _ (fun n hn => ?_) (fun p hp => ?_) (fun n hn => ?_)
  · exact ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp (mem_filter.mp (active_of_body hn)).2.2
  · have hord := pair_order _ (body_order X) p hp
    have hfirst := pair_order _ (body_order X) _ h.first_mem
    have hlast := pair_order _ (body_order X) _ h.last_mem
    have hlo : h.first.1 ≤ p.1 ↔ h.first.1 ≤ p.2 := by
      rcases pair_separation _ (body_order X) _ h.first_mem p hp with he | he | he
      · rw [← he]; omega
      · omega
      · omega
    have hhi : p.1 ≤ h.last.2 ↔ p.2 ≤ h.last.2 := by
      rcases pair_separation _ (body_order X) p hp _ h.last_mem with he | he | he
      · rw [he]; omega
      · omega
      · omega
    simp [kept, hlo, hhi]
  · have ht := remainder_after _ (body_order X) _ h.last_mem hn
    exact decide_eq_false_iff_not.mpr (fun hy => (not_lt_of_ge hy.2) ht)

private theorem get_filter_card {α : Type*} (l : List α) (f : α → Bool) :
    (univ.filter (fun i : Fin l.length => f (l.get i) = true)).card = (l.filter f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hp (xs : List α) :
        (univ.filter (fun i : Fin xs.length => f (xs.get i) = true)).card =
          ∑ i : Fin xs.length, if f (xs.get i) = true then 1 else 0 := by
      rw [← sum_filter]; simp
    rw [hp] at ih
    rw [hp]
    change (∑ i : Fin (l.length+1), if f ((a :: l).get i) = true then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    change (if f a = true then 1 else 0) +
      (∑ i : Fin l.length, if f (l.get i) = true then 1 else 0) = _
    rw [ih]
    cases hf : f a
    · simp [hf]
    · simp [hf, Nat.add_comm]

def demandList (reverse : Bool) (X : ℕ) := if reverse then negatives X else positives X

def supplyList (reverse : Bool) (X : ℕ) := if reverse then positives X else negatives X

abbrev Demand (reverse : Bool) (X : ℕ) := Fin (demandList reverse X).length

abbrev Supply (reverse : Bool) (X : ℕ) := Fin (supplyList reverse X).length

noncomputable def neighbors : (reverse : Bool) → (X : ℕ) → Demand reverse X →
    Finset (Supply reverse X)
  | false, X => positiveNeighbors X
  | true, X => negativeNeighbors X

def Hull.on {X : ℕ} (h : Hull X) (xs : List (ℕ × ℕ)) : Finset (Fin xs.length) :=
  univ.filter (fun i => kept h.first.1 h.last.2 (xs.get i).1 = true)

def pairProduct (p : ℕ × ℕ) : ℕ := p.1 * p.2

private theorem product_lt_of_separation {X : ℕ} {p w : ℕ × ℕ}
    (hp : p ∈ pairs (body X)) (hw : w ∈ pairs (body X)) (h : p.2 < w.1) :
    pairProduct p < pairProduct w := by
  have hp' := pair_order _ (body_order X) p hp
  have hw' := pair_order _ (body_order X) w hw
  have hpos := active_pos (pair_entries hw).1
  exact (Nat.mul_le_mul_right p.2 (by omega : p.1 ≤ w.1)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (by omega : p.2 < w.2) hpos)

/-- On actual paired support the denominator hull and the product hull select
the same pairs, including their endpoints. -/
theorem kept_iff_product_hull {X : ℕ} (h : Hull X) {p : ℕ × ℕ}
    (hp : p ∈ pairs (body X)) :
    kept h.first.1 h.last.2 p.1 = true ↔
      pairProduct h.first ≤ pairProduct p ∧ pairProduct p ≤ pairProduct h.last := by
  have hp' := pair_order _ (body_order X) p hp
  have hf := pair_order _ (body_order X) _ h.first_mem
  have hl := pair_order _ (body_order X) _ h.last_mem
  have hlo : h.first.1 ≤ p.1 ↔ pairProduct h.first ≤ pairProduct p := by
    rcases pair_separation _ (body_order X) _ h.first_mem p hp with he | he | he
    · simp [he]
    · have ht := product_lt_of_separation h.first_mem hp he
      omega
    · have ht := product_lt_of_separation hp h.first_mem he
      omega
  have hhi : p.1 ≤ h.last.2 ↔ pairProduct p ≤ pairProduct h.last := by
    rcases pair_separation _ (body_order X) p hp _ h.last_mem with he | he | he
    · simp [he, hl.le]
    · have ht := product_lt_of_separation hp h.last_mem he
      omega
    · have ht := product_lt_of_separation h.last_mem hp he
      omega
  simp [kept, hlo, hhi]

def sign (reverse : Bool) : ℝ := if reverse then -1 else 1

noncomputable def Hull.signed {X : ℕ} (h : Hull X) (reverse : Bool) : ℝ :=
  sign reverse * (intervalSum h.first.1 h.last.2 : ℝ) / 2

theorem signed_hull_card {X : ℕ} (h : Hull X) (reverse : Bool) :
    h.signed reverse = (h.on (demandList reverse X)).card -
      (h.on (supplyList reverse X)).card := by
  have hi := signed_hull_lists h
  rw [← get_filter_card, ← get_filter_card] at hi
  have hr : (intervalSum h.first.1 h.last.2 : ℝ) =
      2 * (((h.on (positives X)).card : ℝ) - (h.on (negatives X)).card) := by
    exact_mod_cast hi
  cases reverse
  · simp [Hull.signed, sign, demandList, supplyList, hr]
  · simp [Hull.signed, sign, demandList, supplyList, hr]
    ring

noncomputable def deficit {α β : Type*} [DecidableEq β]
    (N : α → Finset β) (Q : Finset α) : ℝ := Q.card - (Q.biUnion N).card

def Maximizing {α β : Type*} [DecidableEq β]
    (N : α → Finset β) (Q : Finset α) : Prop := ∀ A, deficit N A ≤ deficit N Q

theorem exists_maximizing {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (N : α → Finset β) : ∃ Q, Maximizing N Q := by
  obtain ⟨Q, _, hQ⟩ := exists_max_image (univ : Finset (Finset α)) (deficit N) ⟨∅, mem_univ _⟩
  exact ⟨Q, fun A => hQ A (mem_univ _)⟩

theorem exists_minimal_maximizing {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (N : α → Finset β) : ∃ Q, Maximizing N Q ∧ ∀ A ⊂ Q, ¬ Maximizing N A := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := exists_maximizing N
  let M := (univ : Finset (Finset α)).filter (Maximizing N)
  have hM : M.Nonempty := ⟨Q₀, mem_filter.mpr ⟨mem_univ _, hQ₀⟩⟩
  obtain ⟨Q, hQ, hmin⟩ := exists_min_image M card hM
  refine ⟨Q, (mem_filter.mp hQ).2, fun A hA hm => ?_⟩
  have hle := hmin A (mem_filter.mpr ⟨mem_univ _, hm⟩)
  exact (not_lt_of_ge hle) (card_lt_card hA)

noncomputable def correction {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D T : Finset α) (S U : Finset β) : ℝ := (S \ U).card - (D \ T).card - (U \ S).card

private theorem correction_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D T : Finset α) (S U : Finset β) (hT : T ⊆ D) :
    (T.card : ℝ) - U.card = (D.card : ℝ) - S.card + correction D T S U := by
  have h₁ := card_sdiff_add_card_inter D T
  have h₂ := card_sdiff_add_card_inter S U
  have h₃ := card_sdiff_add_card_inter U S
  rw [inter_eq_right.mpr hT] at h₁
  rw [inter_comm U S] at h₃
  unfold correction
  have push (a b c : ℕ) (h : a+b=c) : (a : ℝ)+b=c := by exact_mod_cast h
  linarith [push _ _ _ h₁, push _ _ _ h₂, push _ _ _ h₃]

/-- A finite certificate for a cut partition into aligned hulls and disjoint
neighbor sets. Each selected shell must lie in its own recorded hull. -/
structure Regions (reverse : Bool) (X : ℕ) (Q : Finset (Demand reverse X)) where
  hulls : Finset (Hull X)
  region : Hull X → Finset (Demand reverse X)
  inside : ∀ h ∈ hulls, region h ⊆ h.on (demandList reverse X)
  cover : hulls.biUnion region = Q
  demand_disjoint : (hulls : Set (Hull X)).PairwiseDisjoint region
  supply_disjoint : (hulls : Set (Hull X)).PairwiseDisjoint
    (fun h => (region h).biUnion (neighbors reverse X))
  interval_disjoint : (hulls : Set (Hull X)).PairwiseDisjoint Hull.interval

private theorem demand_pair {r X} (i : Demand r X) :
    (demandList r X).get i ∈ pairs (body X) := by
  have hs (sign : ℤ) (j : Fin (ofSign (body X) sign).length) :
      (ofSign (body X) sign).get j ∈ pairs (body X) :=
    (List.mem_filter.mp (List.get_mem _ _)).1
  cases r
  · exact hs 1 i
  · exact hs (-1) i

/-- Every cut has an aligned hull certificate, using its outermost selected
pairs. Splitting into several hulls is available when their supply is disjoint. -/
theorem regions_exist {r X} (Q : Finset (Demand r X)) : Nonempty (Regions r X Q) := by
  classical
  by_cases hQ : Q.Nonempty
  · let value := (demandList r X).get
    obtain ⟨i, hi, hmin⟩ := exists_min_image Q (fun i => (value i).1) hQ
    obtain ⟨j, hj, hmax⟩ := exists_max_image Q (fun i => (value i).1) hQ
    have hj' := pair_order _ (body_order X) _ (demand_pair j)
    let h : Hull X := ⟨value i, value j, demand_pair i, demand_pair j,
      (hmin j hj).trans hj'.le⟩
    have hinside : Q ⊆ h.on (demandList r X) := by
      intro a ha
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact decide_eq_true ⟨hmin a ha, (hmax a ha).trans hj'.le⟩
    have hs {α : Type} (f : Hull X → Finset α) :
        (({h} : Finset (Hull X)) : Set (Hull X)).PairwiseDisjoint f := by
      intro a ha b hb hab
      have ha' : a = h := mem_singleton.mp ha
      have hb' : b = h := mem_singleton.mp hb
      exact (hab (ha'.trans hb'.symm)).elim
    refine ⟨⟨{h}, fun _ => Q, ?_, by simp, hs _, hs _, hs _⟩⟩
    intro k hk
    rw [mem_singleton.mp hk]
    exact hinside
  · have he : Q = ∅ := not_nonempty_iff_eq_empty.mp hQ
    subst Q
    exact ⟨⟨∅, fun _ => ∅, by simp, by simp,
      by simp [Set.PairwiseDisjoint, Set.Pairwise],
      by simp [Set.PairwiseDisjoint, Set.Pairwise],
      by simp [Set.PairwiseDisjoint, Set.Pairwise]⟩⟩

noncomputable def Regions.A {r X Q} (R : Regions r X Q) : ℝ :=
  ∑ h ∈ R.hulls, h.signed r

noncomputable def Regions.C {r X Q} (R : Regions r X Q) : ℝ :=
  ∑ h ∈ R.hulls, correction (h.on (demandList r X)) (R.region h) (h.on (supplyList r X))
    ((R.region h).biUnion (neighbors r X))

noncomputable def Regions.selected {r X Q} (R : Regions r X Q) : Finset ℕ :=
  R.hulls.biUnion Hull.interval

theorem signed_selected_union {r X Q} (R : Regions r X Q) :
    R.A = sign r * ((∑ n ∈ R.selected, μ n : ℤ) : ℝ) / 2 := by
  unfold Regions.A Regions.selected
  rw [sum_biUnion R.interval_disjoint, Int.cast_sum, mul_sum, sum_div]
  exact sum_congr rfl (fun h _ => rfl)

theorem selected_and_gap_sum {r X Q} (R : Regions r X Q) (paired : Finset ℕ)
    (h : R.selected ⊆ paired) :
    (∑ n ∈ R.selected, μ n) + ∑ n ∈ paired \ R.selected, μ n = ∑ n ∈ paired, μ n := by
  rw [add_comm, sum_sdiff h]

/-- The non-boundary support of the actual globally aligned band. -/
def pairedSupport (X : ℕ) : Finset ℕ := (body X).toFinset \ (remainder (body X)).toFinset

private theorem selected_nonzero_is_paired {r X Q} (R : Regions r X Q) {n : ℕ}
    (hn : n ∈ R.selected) (hm : μ n ≠ 0) : n ∈ pairedSupport X := by
  obtain ⟨h, _, hn⟩ := mem_biUnion.mp hn
  obtain ⟨hn', hc⟩ := mem_filter.mp hn
  obtain ⟨hl, hr⟩ := mem_Icc.mp hn'
  have hu := mem_Ioc.mp (mem_filter.mp (active_of_body (pair_entries h.first_mem).1)).1
  have hv := mem_Ioc.mp (mem_filter.mp (active_of_body (pair_entries h.last_mem).2)).1
  have hb : n ∈ band X := (mem_sort _).mpr
    (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hc, hm⟩)
  have htake : (band X).take (prefixOffset X) ++ body X = band X :=
    List.take_append_drop _ _
  have hs : ((band X).take (prefixOffset X) ++ body X).Pairwise (· < ·) := by
    rw [htake]
    exact band_order X
  have hnBody : n ∈ body X := by
    rw [← htake, List.mem_append] at hb
    rcases hb with ht | ht
    · have := (List.pairwise_append.mp hs).2.2 n ht h.first.1 (pair_entries h.first_mem).1
      omega
    · exact ht
  refine mem_sdiff.mpr ⟨List.mem_toFinset.mpr hnBody, fun hm => ?_⟩
  have := remainder_after _ (body_order X) _ h.last_mem (List.mem_toFinset.mp hm)
  omega

/-- The omitted gap sum is over the actual paired support, while zero weights
in the closed denominator intervals have no effect. -/
theorem paired_gap_sum {r X Q} (R : Regions r X Q) :
    (∑ n ∈ R.selected, μ n) + ∑ n ∈ pairedSupport X \ R.selected, μ n =
      ∑ n ∈ pairedSupport X, μ n := by
  have hsum : ∑ n ∈ R.selected ∩ pairedSupport X, μ n = ∑ n ∈ R.selected, μ n := by
    apply sum_subset inter_subset_left
    intro n hn hnot
    by_contra hm
    exact hnot (mem_inter.mpr ⟨hn, selected_nonzero_is_paired R hn hm⟩)
  have he : pairedSupport X \ (R.selected ∩ pairedSupport X) = pairedSupport X \ R.selected := by
    ext n
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [← hsum, ← he, add_comm, sum_sdiff inter_subset_right]

theorem deficit_eq_A_add_C {r X Q} (R : Regions r X Q) :
    deficit (neighbors r X) Q = R.A + R.C := by
  classical
  have hunion : Q.biUnion (neighbors r X) =
      R.hulls.biUnion (fun h => (R.region h).biUnion (neighbors r X)) := by
    conv_lhs => rw [← R.cover]
    ext n
    simp only [mem_biUnion]
    constructor
    · rintro ⟨p, ⟨h, hh, hp⟩, hn⟩
      exact ⟨h, hh, p, hp, hn⟩
    · rintro ⟨h, hh, p, hp, hn⟩
      exact ⟨p, ⟨h, hh, hp⟩, hn⟩
  have hd := (congrArg Finset.card R.cover).symm.trans (card_biUnion R.demand_disjoint)
  unfold deficit Regions.A Regions.C
  rw [hd, hunion, card_biUnion R.supply_disjoint]
  push_cast
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro h hh
  rw [signed_hull_card]
  exact correction_eq _ _ _ _ (R.inside h hh)

def JointRegionalBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧ ∀ X : ℕ, 1 ≤ X →
    ∀ r : Bool, ∃ Q : Finset (Demand r X), ∃ R : Regions r X Q,
      Maximizing (neighbors r X) Q ∧ R.A + R.C ≤ c * (X : ℝ) ^ ((1 / 2 : ℝ) + ε)

/-- A bound on the two maximizing cuts suffices. The finite graph need not
bound the signed and correction terms separately. -/
theorem uniformHallCap_of_joint (h : JointRegionalBound) : UniformHallCap := by
  intro ε he
  obtain ⟨c, hc, hb⟩ := h ε he
  refine ⟨c+1, by positivity, fun X hX => ?_⟩
  let w : ℝ := (X : ℝ) ^ ((1 / 2 : ℝ) + ε)
  let k : ℕ := ⌈c*w⌉₊
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hw : 1 ≤ w := Real.one_le_rpow hx (by positivity)
  have hk : c*w ≤ k := Nat.le_ceil _
  have hbound (r : Bool) (T : Finset (Demand r X)) :
      T.card ≤ (T.biUnion (neighbors r X)).card + k := by
    obtain ⟨Q, R, hQ, hs⟩ := hb X hX r
    have hcut := (hQ T).trans ((deficit_eq_A_add_C R).le.trans (hs.trans hk))
    unfold deficit at hcut
    exact_mod_cast (show (T.card : ℝ) ≤ (T.biUnion (neighbors r X)).card + k by linarith)
  refine ⟨k, ⟨hbound false, hbound true⟩, ?_⟩
  have hc' : 0 ≤ c*w := mul_nonneg hc (by linarith)
  have hceil : (k : ℝ) < c*w+1 := Nat.ceil_lt_add_one hc'
  rw [add_mul]
  linarith

theorem jointRegionalBound_iff_uniformHallCap : JointRegionalBound ↔ UniformHallCap := by
  refine ⟨uniformHallCap_of_joint, ?_⟩
  intro h ε he
  obtain ⟨c, hc, hcap⟩ := h ε he
  refine ⟨c, hc, fun X hX r => ?_⟩
  classical
  obtain ⟨k, hk, hbound⟩ := hcap X hX
  obtain ⟨Q, hQ⟩ := exists_maximizing (neighbors r X)
  obtain ⟨R⟩ := regions_exist Q
  refine ⟨Q, R, hQ, ?_⟩
  rw [← deficit_eq_A_add_C R]
  apply le_trans _ hbound
  have hcut : Q.card ≤ (Q.biUnion (neighbors r X)).card + k := by
    cases r
    · exact hk.1 Q
    · exact hk.2 Q
  unfold deficit
  have ht : (Q.card : ℝ) ≤ (Q.biUnion (neighbors r X)).card + k := by exact_mod_cast hcut
  linarith

theorem uniformHallCap_of_split
    (h : ∀ ε : ℝ, 0 < ε → ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ r : Bool, ∃ Q : Finset (Demand r X), ∃ R : Regions r X Q,
        Maximizing (neighbors r X) Q ∧ R.A ≤ a * (X : ℝ) ^ ((1 / 2 : ℝ) + ε) ∧
        max 0 R.C ≤ c * (X : ℝ) ^ ((1 / 2 : ℝ) + ε)) : UniformHallCap := by
  apply uniformHallCap_of_joint
  intro ε he
  obtain ⟨a, c, ha, hc, hh⟩ := h ε he
  refine ⟨a+c, add_nonneg ha hc, fun X hX r => ?_⟩
  obtain ⟨Q, R, hQ, hA, hC⟩ := hh X hX r
  exact ⟨Q, R, hQ, by rw [add_mul]; exact add_le_add hA ((le_max_right 0 R.C).trans hC)⟩

#print axioms signed_hull_lists
#print axioms kept_iff_product_hull
#print axioms signed_hull_card
#print axioms exists_minimal_maximizing
#print axioms regions_exist
#print axioms signed_selected_union
#print axioms selected_and_gap_sum
#print axioms paired_gap_sum
#print axioms deficit_eq_A_add_C
#print axioms uniformHallCap_of_joint
#print axioms jointRegionalBound_iff_uniformHallCap
#print axioms uniformHallCap_of_split

end FVLT.RegionalHall
