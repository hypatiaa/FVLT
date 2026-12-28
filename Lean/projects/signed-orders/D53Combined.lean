import CommonFibre50
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset CommonFibre50

namespace D53Combined

/-!
## Part A: Disjoint Sign-Reversing Matchings and Order-Independent Wheel + Cross-Core Floor
-/

/-- A vertex-disjoint sign-reversing matching on `S` is given by `A ⊆ S` and an injection `f`
sending `A` into `S \ A` with `w a + w (f a) = 0`. -/
structure DisjointMatching (S : Finset ℕ) (w : ℕ → ℤ) where
  A : Finset ℕ
  f : ℕ → ℕ
  hA : A ⊆ S
  hf_mem : ∀ a ∈ A, f a ∈ S
  hf_inj : Set.InjOn f A
  hdisj : Disjoint A (A.image f)
  hsign : ∀ a ∈ A, w a + w (f a) = 0

def DisjointMatching.matched {S : Finset ℕ} {w : ℕ → ℤ} (M : DisjointMatching S w) : Finset ℕ :=
  M.A ∪ M.A.image M.f

def DisjointMatching.unmatched {S : Finset ℕ} {w : ℕ → ℤ} (M : DisjointMatching S w) : Finset ℕ :=
  S \ M.matched

lemma DisjointMatching.matched_subset {S : Finset ℕ} {w : ℕ → ℤ} (M : DisjointMatching S w) :
    M.matched ⊆ S := by
  intro x hx
  rcases mem_union.mp hx with hA | hB
  · exact M.hA hA
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
    exact M.hf_mem a ha

theorem matching_exact_partition {S : Finset ℕ} {w : ℕ → ℤ} (M : DisjointMatching S w) :
    M.unmatched.card + 2 * M.A.card = S.card := by
  have hsub := M.matched_subset
  have hcard_m : M.matched.card = 2 * M.A.card := by
    rw [DisjointMatching.matched, card_union_of_disjoint M.hdisj, card_image_of_injOn M.hf_inj]
    omega
  have hpart : M.unmatched.card + M.matched.card = S.card := by
    rw [DisjointMatching.unmatched, card_sdiff_of_subset hsub]
    have hle := card_le_card hsub
    omega
  omega

theorem matching_preserves_signed_sum {S : Finset ℕ} {w : ℕ → ℤ} (M : DisjointMatching S w) :
    ∑ n ∈ M.unmatched, w n = ∑ n ∈ S, w n := by
  have hsub := M.matched_subset
  have hsum_m : ∑ n ∈ M.matched, w n = 0 := by
    rw [DisjointMatching.matched, sum_union M.hdisj, sum_image (fun x hx y hy h => M.hf_inj hx hy h)]
    rw [← sum_add_distrib]
    exact sum_eq_zero (fun a ha => M.hsign a ha)
  have hsplit : ∑ n ∈ M.unmatched, w n + ∑ n ∈ M.matched, w n = ∑ n ∈ S, w n := by
    rw [DisjointMatching.unmatched]
    exact sum_sdiff hsub
  omega

lemma abs_sum_le_card_of_abs_le_one {T : Finset ℕ} {w : ℕ → ℤ}
    (hw : ∀ n ∈ T, |w n| ≤ 1) : |∑ n ∈ T, w n| ≤ (T.card : ℤ) := by
  calc |∑ n ∈ T, w n|
      ≤ ∑ n ∈ T, |w n| := abs_sum_le_sum_abs w T
    _ ≤ ∑ _n ∈ T, (1 : ℤ) := sum_le_sum hw
    _ = (T.card : ℤ) := by simp

theorem unmatched_card_ge_abs_signed_sum {S : Finset ℕ} {w : ℕ → ℤ}
    (hw : ∀ n ∈ S, |w n| ≤ 1) (M : DisjointMatching S w) :
    |∑ n ∈ S, w n| ≤ (M.unmatched.card : ℤ) := by
  rw [← matching_preserves_signed_sum M]
  exact abs_sum_le_card_of_abs_le_one (fun n hn => hw n (mem_sdiff.mp hn).1)

/-- Order-independent combined wheel + cross-core lower bound:
For any core map `c : ℕ → ℕ`, let `A_total = ∑ m ∈ S.image c, |∑ n ∈ S.filter (c · = m), w n|`.
Any vertex-disjoint sign-reversing matching `M` whose cross-core pairs are
`A_cross = M.A.filter (fun a => c (M.f a) ≠ c a)` leaves at least `A_total - 2 * A_cross.card`
unmatched elements, regardless of pass order or interleaving. -/
theorem combined_wheel_cross_lower_bound {S : Finset ℕ} {w : ℕ → ℤ} (c : ℕ → ℕ)
    (hw : ∀ n ∈ S, |w n| ≤ 1) (M : DisjointMatching S w) :
    (∑ m ∈ S.image c, |∑ n ∈ S.filter (fun x => c x = m), w n|) ≤
      (M.unmatched.card : ℤ) + 2 * ((M.A.filter (fun a => c (M.f a) ≠ c a)).card : ℤ) := by
  set A_in := M.A.filter (fun a => c (M.f a) = c a)
  set A_cr := M.A.filter (fun a => c (M.f a) ≠ c a)
  -- For each core m, the sum over S_m splits into unmatched_m + matched_in_m + cross_m.
  -- Every within-core pair contributes 0 to its core sum.
  have hcore : ∀ m ∈ S.image c,
      |∑ n ∈ S.filter (fun x => c x = m), w n| ≤
        ((M.unmatched.filter (fun x => c x = m)).card : ℤ) +
        ((A_cr.filter (fun a => c a = m)).card : ℤ) +
        ((A_cr.filter (fun a => c (M.f a) = m)).card : ℤ) := by
    intro m _
    have hsplit : ∑ n ∈ S.filter (fun x => c x = m), w n =
        ∑ n ∈ M.unmatched.filter (fun x => c x = m), w n +
        ∑ n ∈ M.matched.filter (fun x => c x = m), w n := by
      have hsub := M.matched_subset
      have h1 : S.filter (fun x => c x = m) =
          (M.unmatched.filter (fun x => c x = m)) ∪ (M.matched.filter (fun x => c x = m)) := by
        ext x
        simp only [mem_filter, mem_union, DisjointMatching.unmatched, mem_sdiff]
        tauto
      have hdisj : Disjoint (M.unmatched.filter (fun x => c x = m))
          (M.matched.filter (fun x => c x = m)) := by
        refine disjoint_left.mpr (fun x h1 h2 => ?_)
        exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      rw [h1, sum_union hdisj]
    have hmatched_eq : ∑ n ∈ M.matched.filter (fun x => c x = m), w n =
        ∑ a ∈ A_cr.filter (fun a => c a = m), w a +
        ∑ a ∈ A_cr.filter (fun a => c (M.f a) = m), w (M.f a) := by
      have hm_union : M.matched.filter (fun x => c x = m) =
          M.A.filter (fun x => c x = m) ∪ (M.A.image M.f).filter (fun x => c x = m) := by
        rw [DisjointMatching.matched, filter_union]
      have hm_disj : Disjoint (M.A.filter (fun x => c x = m))
          ((M.A.image M.f).filter (fun x => c x = m)) :=
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) M.hdisj
      rw [hm_union, sum_union hm_disj]
      have himg : (M.A.image M.f).filter (fun x => c x = m) =
          (M.A.filter (fun a => c (M.f a) = m)).image M.f := by
        ext x
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hc⟩; exact ⟨a, ⟨ha, hc⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hc⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hc⟩
      rw [himg, sum_image (fun x hx y hy h => M.hf_inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)]
      -- Split M.A into A_in and A_cr
      have hA_split : M.A.filter (fun a => c a = m) =
          A_in.filter (fun a => c a = m) ∪ A_cr.filter (fun a => c a = m) := by
        ext a; simp only [A_in, A_cr, mem_filter, mem_union]; tauto
      have hA_disj : Disjoint (A_in.filter (fun a => c a = m)) (A_cr.filter (fun a => c a = m)) := by
        refine disjoint_left.mpr (fun a h1 h2 => ?_)
        have h1' := (mem_filter.mp (mem_filter.mp h1).1).2
        have h2' := (mem_filter.mp (mem_filter.mp h2).1).2
        exact h2' h1'
      have hB_split : M.A.filter (fun a => c (M.f a) = m) =
          A_in.filter (fun a => c (M.f a) = m) ∪ A_cr.filter (fun a => c (M.f a) = m) := by
        ext a; simp only [A_in, A_cr, mem_filter, mem_union]; tauto
      have hB_disj : Disjoint (A_in.filter (fun a => c (M.f a) = m))
          (A_cr.filter (fun a => c (M.f a) = m)) := by
        refine disjoint_left.mpr (fun a h1 h2 => ?_)
        have h1' := (mem_filter.mp (mem_filter.mp h1).1).2
        have h2' := (mem_filter.mp (mem_filter.mp h2).1).2
        exact h2' h1'
      have hIn_eq : A_in.filter (fun a => c (M.f a) = m) = A_in.filter (fun a => c a = m) := by
        ext a
        simp only [A_in, mem_filter]
        constructor
        · rintro ⟨⟨ha, hce⟩, hfm⟩; exact ⟨⟨ha, hce⟩, hce.symm.trans hfm⟩
        · rintro ⟨⟨ha, hce⟩, ham⟩; exact ⟨⟨ha, hce⟩, hce.trans ham⟩
      rw [hA_split, sum_union hA_disj, hB_split, sum_union hB_disj, hIn_eq]
      have hIn_zero : ∑ a ∈ A_in.filter (fun a => c a = m), w a +
          ∑ a ∈ A_in.filter (fun a => c a = m), w (M.f a) = 0 := by
        rw [← sum_add_distrib]
        exact sum_eq_zero (fun a ha => M.hsign a (mem_filter.mp (mem_filter.mp ha).1).1)
      omega
    rw [hsplit, hmatched_eq]
    have h1 : |∑ n ∈ M.unmatched.filter (fun x => c x = m), w n| ≤
        ((M.unmatched.filter (fun x => c x = m)).card : ℤ) :=
      abs_sum_le_card_of_abs_le_one (fun n hn => hw n (mem_sdiff.mp (mem_filter.mp hn).1).1)
    have h2 : |∑ a ∈ A_cr.filter (fun a => c a = m), w a| ≤
        ((A_cr.filter (fun a => c a = m)).card : ℤ) :=
      abs_sum_le_card_of_abs_le_one (fun a ha => hw a (M.hA (mem_filter.mp (mem_filter.mp ha).1).1))
    have h3 : |∑ a ∈ A_cr.filter (fun a => c (M.f a) = m), w (M.f a)| ≤
        ((A_cr.filter (fun a => c (M.f a) = m)).card : ℤ) := by
      calc |∑ a ∈ A_cr.filter (fun a => c (M.f a) = m), w (M.f a)|
          ≤ ∑ a ∈ A_cr.filter (fun a => c (M.f a) = m), |w (M.f a)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ A_cr.filter (fun a => c (M.f a) = m), (1 : ℤ) :=
            sum_le_sum (fun a ha => hw (M.f a) (M.hf_mem a (mem_filter.mp (mem_filter.mp ha).1).1))
        _ = ((A_cr.filter (fun a => c (M.f a) = m)).card : ℤ) := by simp
    have htri := abs_add_le (∑ n ∈ M.unmatched.filter (fun x => c x = m), w n)
      (∑ a ∈ A_cr.filter (fun a => c a = m), w a + ∑ a ∈ A_cr.filter (fun a => c (M.f a) = m), w (M.f a))
    have htri2 := abs_add_le (∑ a ∈ A_cr.filter (fun a => c a = m), w a)
      (∑ a ∈ A_cr.filter (fun a => c (M.f a) = m), w (M.f a))
    linarith
  have hsum_le := sum_le_sum hcore
  simp only [sum_add_distrib] at hsum_le
  -- Collapse the three fibre-card sums using Finset.card_eq_sum_card_fiberwise
  have hU_fib : ∑ m ∈ S.image c, ((M.unmatched.filter (fun x => c x = m)).card : ℤ) =
      (M.unmatched.card : ℤ) := by
    have hnat : ∑ m ∈ S.image c, (M.unmatched.filter (fun x => c x = m)).card = M.unmatched.card := by
      rw [← card_eq_sum_card_fiberwise (f := c) (s := M.unmatched) (t := S.image c)
        (fun x hx => mem_image_of_mem c (mem_sdiff.mp hx).1)]
    exact_mod_cast hnat
  have hA1_fib : ∑ m ∈ S.image c, ((A_cr.filter (fun a => c a = m)).card : ℤ) = (A_cr.card : ℤ) := by
    have hnat : ∑ m ∈ S.image c, (A_cr.filter (fun a => c a = m)).card = A_cr.card := by
      rw [← card_eq_sum_card_fiberwise (f := c) (s := A_cr) (t := S.image c)
        (fun a ha => mem_image_of_mem c (M.hA (mem_filter.mp ha).1))]
    exact_mod_cast hnat
  have hA2_fib : ∑ m ∈ S.image c, ((A_cr.filter (fun a => c (M.f a) = m)).card : ℤ) = (A_cr.card : ℤ) := by
    have hnat : ∑ m ∈ S.image c, (A_cr.filter (fun a => c (M.f a) = m)).card = A_cr.card := by
      rw [← card_eq_sum_card_fiberwise (f := fun a => c (M.f a)) (s := A_cr) (t := S.image c)
        (fun a ha => mem_image_of_mem c (M.hf_mem a (mem_filter.mp ha).1))]
    exact_mod_cast hnat
  linarith

theorem combined_wheel_ps_lower_bound {S : Finset ℕ} {w : ℕ → ℤ} (c : ℕ → ℕ)
    (hw : ∀ n ∈ S, |w n| ≤ 1) (M : DisjointMatching S w)
    (hcross_prime : ∀ a ∈ M.A, c (M.f a) ≠ c a → a.Prime) :
    (∑ m ∈ S.image c, |∑ n ∈ S.filter (fun x => c x = m), w n|) ≤
      (M.unmatched.card : ℤ) + 2 * ((S.filter Nat.Prime).card : ℤ) := by
  have h1 := combined_wheel_cross_lower_bound c hw M
  have hsub : M.A.filter (fun a => c (M.f a) ≠ c a) ⊆ S.filter Nat.Prime := by
    intro a ha
    obtain ⟨haA, hne⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨M.hA haA, hcross_prime a haA hne⟩
  have hle : ((M.A.filter (fun a => c (M.f a) ≠ c a)).card : ℤ) ≤ ((S.filter Nat.Prime).card : ℤ) := by
    exact_mod_cast card_le_card hsub
  linarith

/-!
## Part B: Divisor-Restricted Layer Moves, Upper-Fifth Hall Cut, and Signed-Sum Lower Bound
-/

/-- On the dyadic band `(X/2, X]`, no divisor-restricted move `v = q * u` with `q` prime exists. -/
theorem band_divisor_moves_empty {X u v q : ℕ} (hu : u ∈ band X) (hv : v ∈ band X)
    (hq : q.Prime) : v ≠ q * u := by
  obtain ⟨hlo, _⟩ := mem_Ioc.mp (mem_filter.mp hu).1
  obtain ⟨_, hhi⟩ := mem_Ioc.mp (mem_filter.mp hv).1
  have hq2 : 2 ≤ q := hq.two_le
  have hmul : 2 * u ≤ q * u := Nat.mul_le_mul_right u hq2
  omega

/-- Any coprime-6 integer `v ≤ X` with `v = q * u` and `q` prime forces `5 ≤ q` and `u ≤ X / 5`. -/
theorem prefix_divisor_edge_small_endpoint {X u v q : ℕ} (hv_le : v ≤ X)
    (hv_cop : v.Coprime 6) (hq : q.Prime) (hdiv : v = q * u) :
    5 ≤ q ∧ u ≤ X / 5 := by
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    have hd : 2 ∣ v := ⟨u, hdiv⟩
    have hg : 2 ∣ Nat.gcd v 6 := Nat.dvd_gcd hd (by decide)
    rw [hv_cop.gcd_eq_one] at hg
    omega
  have hq3 : q ≠ 3 := by
    intro h3
    subst h3
    have hd : 3 ∣ v := ⟨u, hdiv⟩
    have hg : 3 ∣ Nat.gcd v 6 := Nat.dvd_gcd hd (by decide)
    rw [hv_cop.gcd_eq_one] at hg
    omega
  have hq4 : q ≠ 4 := by
    intro h4; subst h4; exact absurd hq (by decide)
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  have h5u : 5 * u ≤ X := by
    have := Nat.mul_le_mul_right u hq5
    omega
  exact ⟨hq5, by omega⟩

/-- General finite bipartite Hall-cut lower bound on unmatched vertices in `O`. -/
theorem bipartite_hall_cut_bound {O E A_M H_O L_E : Finset ℕ} {f : ℕ → ℕ} {R : ℕ → ℕ → Prop}
    (hf_mem : ∀ u ∈ A_M, f u ∈ E) (hf_inj : Set.InjOn f A_M)
    (hf_rel : ∀ u ∈ A_M, R u (f u))
    (hHO : H_O ⊆ O) (hN : ∀ u ∈ H_O, ∀ v ∈ E, R u v → v ∈ L_E) :
    H_O.card ≤ (O \ A_M).card + L_E.card := by
  have hsub : H_O ⊆ (O \ A_M) ∪ (H_O ∩ A_M) := by
    intro u hu
    by_cases hm : u ∈ A_M
    · exact mem_union_right _ (mem_inter.mpr ⟨hu, hm⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hHO hu, hm⟩)
  have h1 : H_O.card ≤ (O \ A_M).card + (H_O ∩ A_M).card :=
    le_trans (card_le_card hsub) (card_union_le _ _)
  have himg_sub : (H_O ∩ A_M).image f ⊆ L_E := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    obtain ⟨huH, huA⟩ := mem_inter.mp hu
    exact hN u huH (f u) (hf_mem u huA) (hf_rel u huA)
  have h2 : (H_O ∩ A_M).card ≤ L_E.card := by
    have hinj : Set.InjOn f ↑(H_O ∩ A_M) :=
      hf_inj.mono (by intro x hx; exact (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).2)
    rw [← card_image_of_injOn hinj]
    exact card_le_card himg_sub
  omega

/-- General bipartite signed-sum lower bound: `||O| - |E|| ≤ |U_rem|`. -/
theorem bipartite_signed_sum_lower_bound {O E A_M : Finset ℕ} {f : ℕ → ℕ}
    (hOE : Disjoint O E) (hAM : A_M ⊆ O) (hf_mem : ∀ u ∈ A_M, f u ∈ E)
    (hf_inj : Set.InjOn f A_M) :
    |(O.card : ℤ) - (E.card : ℤ)| ≤ (((O \ A_M) ∪ (E \ A_M.image f)).card : ℤ) := by
  have hdisj_rem : Disjoint (O \ A_M) (E \ A_M.image f) :=
    Disjoint.mono sdiff_subset sdiff_subset hOE
  have himg_sub : A_M.image f ⊆ E := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact hf_mem u hu
  have hcard_img : (A_M.image f).card = A_M.card := card_image_of_injOn hf_inj
  have hleO : A_M.card ≤ O.card := card_le_card hAM
  have hleE : A_M.card ≤ E.card := by rw [← hcard_img]; exact card_le_card himg_sub
  have hcardU : ((O \ A_M) ∪ (E \ A_M.image f)).card = (O.card - A_M.card) + (E.card - A_M.card) := by
    rw [card_union_of_disjoint hdisj_rem, card_sdiff_of_subset hAM, card_sdiff_of_subset himg_sub, hcard_img]
  rw [hcardU]
  rw [abs_le]
  omega

/-- Uniform linear Hall obstruction for divisor-restricted matchings on the coprime-6 prefix:
every divisor-restricted pair `{a, f a}` has at least one endpoint `≤ X / 5`, so
`|M| ≤ |P(X/5)|` and `|U_rem| + 2 * |P(X/5)| ≥ |P(X)|`. -/
theorem prefix_divisor_matching_residual_floor (X : ℕ) (P : Finset ℕ) (w : ℕ → ℤ)
    (hP_le : ∀ n ∈ P, n ≤ X) (hP_cop : ∀ n ∈ P, n.Coprime 6)
    (M : DisjointMatching P w)
    (hdiv : ∀ a ∈ M.A, ∃ q : ℕ, q.Prime ∧ (M.f a = q * a ∨ a = q * M.f a)) :
    P.card ≤ M.unmatched.card + 2 * (P.filter (fun n => n ≤ X / 5)).card := by
  set L := P.filter (fun n => n ≤ X / 5)
  -- Map each pair a ∈ M.A to its smaller endpoint (which lies in L)
  let g : ℕ → ℕ := fun a => min a (M.f a)
  have hg_mem : ∀ a ∈ M.A, g a ∈ L := by
    intro a ha
    obtain ⟨q, hq, hstep | hstep⟩ := hdiv a ha
    · have hle : a ≤ M.f a := by
        have := Nat.mul_le_mul_right a hq.two_le; omega
      have hsmall := (prefix_divisor_edge_small_endpoint (hP_le _ (M.hf_mem a ha))
        (hP_cop _ (M.hf_mem a ha)) hq hstep).2
      show min a (M.f a) ∈ L
      rw [min_eq_left hle]
      exact mem_filter.mpr ⟨M.hA ha, hsmall⟩
    · have hle : M.f a ≤ a := by
        have := Nat.mul_le_mul_right (M.f a) hq.two_le; omega
      have hsmall := (prefix_divisor_edge_small_endpoint (hP_le _ (M.hA ha))
        (hP_cop _ (M.hA ha)) hq hstep).2
      show min a (M.f a) ∈ L
      rw [min_eq_right hle]
      exact mem_filter.mpr ⟨M.hf_mem a ha, hsmall⟩
  have hg_inj : Set.InjOn g M.A := by
    intro a ha b hb hab
    have hdisj := M.hdisj
    -- g a is either a or M.f a; g b is either b or M.f b
    rcases le_total a (M.f a) with ha_le | ha_ge <;> rcases le_total b (M.f b) with hb_le | hb_ge
    · simp only [g, min_eq_left ha_le, min_eq_left hb_le] at hab; exact hab
    · simp only [g, min_eq_left ha_le, min_eq_right hb_ge] at hab
      exact absurd (hab ▸ ha) (disjoint_left.mp hdisj ha |> fun h => by
        exfalso; exact h (hab ▸ mem_image_of_mem M.f hb))
    · simp only [g, min_eq_right ha_ge, min_eq_left hb_le] at hab
      exfalso; exact disjoint_left.mp hdisj hb (hab ▸ mem_image_of_mem M.f ha)
    · simp only [g, min_eq_right ha_ge, min_eq_right hb_ge] at hab
      exact M.hf_inj ha hb hab
  have hA_le_L : M.A.card ≤ L.card := by
    rw [← card_image_of_injOn hg_inj]
    exact card_le_card (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact hg_mem a ha)
  have hpart := matching_exact_partition M
  omega

end D53Combined
