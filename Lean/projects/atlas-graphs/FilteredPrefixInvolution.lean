import Dilation46

open Finset PrimePairSwap Boundary45 Dilation46

namespace FilteredPrefixInvolution

noncomputable section

/-- The set of admissible cofactors r ∈ [1, n] satisfying Dilation46.ok. -/
def okSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter Dilation46.ok

/-- Set of allowed primes p ∈ [2, n] (prime and Dilation46.ok). -/
def okPrimes (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun p => Nat.Prime p ∧ Dilation46.ok p

/-- Least-allowed-prime bucket for prime p inside okSet n. -/
def lpBucket (n p : ℕ) : Finset ℕ :=
  (okSet n).filter fun r => r.minFac = p

/-- Signed sum of Dilation46.f inside the least-prime bucket p. -/
def lpSum (n p : ℕ) : ℝ :=
  ∑ r ∈ lpBucket n p, Dilation46.f r

/-- Triangle cost of the least-allowed-prime split of Dilation46.F n. -/
def lpCost (n : ℕ) : ℝ :=
  1 + ∑ p ∈ okPrimes n, |lpSum n p|

lemma ok_one : Dilation46.ok 1 := ⟨squarefree_one, Nat.coprime_one_left _⟩

lemma f_one : Dilation46.f 1 = 1 := by
  unfold Dilation46.f
  rw [ite_eq_left ok_one]
  unfold term
  simp [chi.map_one]

lemma chi_ne_zero_of_cop5 {r : ℕ} (hcop5 : Nat.Coprime r 5) : chi.val r ≠ 0 := by
  intro h0
  have hmod : r % 5 = 0 := by
    change res (r % 5) = 0 at h0
    unfold res at h0
    by_cases h1 : r % 5 = 1 ∨ r % 5 = 4
    · rw [ite_eq_left h1] at h0; norm_num at h0
    · rw [ite_eq_right h1] at h0
      by_cases h2 : r % 5 = 0
      · exact h2
      · rw [ite_eq_right h2] at h0; norm_num at h0
  have h1 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hmod) dvd_rfl
  rw [hcop5.gcd_eq_one] at h1
  omega

lemma minFac_mem_okPrimes {n r : ℕ} (hr : r ∈ okSet n) (hr1 : r ≠ 1) :
    r.minFac ∈ okPrimes n := by
  simp only [okSet, Finset.mem_filter, Finset.mem_Icc] at hr
  simp only [okPrimes, Finset.mem_filter, Finset.mem_Icc]
  have hp : Nat.Prime r.minFac := Nat.minFac_prime hr1
  have hdvd : r.minFac ∣ r := Nat.minFac_dvd r
  have hle : r.minFac ≤ n := (Nat.le_of_dvd (by omega) hdvd).trans hr.1.2
  exact ⟨⟨hp.two_le, hle⟩, hp, hp.squarefree, hr.2.2.coprime_dvd_left hdvd⟩

/-- 1. Exact least-allowed-prime decomposition of Dilation46.F n and triangle bound |F n| ≤ lpCost n. -/
theorem F_eq_one_add_sum_leastPrime (n : ℕ) (hn : 1 ≤ n) :
    Dilation46.F n = 1 + ∑ p ∈ okPrimes n, lpSum n p ∧
    |Dilation46.F n| ≤ lpCost n := by
  have hF_ok : Dilation46.F n = ∑ r ∈ okSet n, Dilation46.f r := by
    unfold Dilation46.F okSet
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _
    unfold Dilation46.f; split_ifs <;> rfl
  have h1mem : 1 ∈ okSet n := by
    simp only [okSet, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨le_rfl, hn⟩, ok_one⟩
  have hsplit : ∑ r ∈ okSet n, Dilation46.f r =
      Dilation46.f 1 + ∑ r ∈ (okSet n).erase 1, Dilation46.f r :=
    (Finset.add_sum_erase _ _ h1mem).symm
  have hfib : ∑ r ∈ (okSet n).erase 1, Dilation46.f r =
      ∑ p ∈ okPrimes n, lpSum n p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := okPrimes n)]
    · apply Finset.sum_congr rfl
      intro p hp
      unfold lpSum lpBucket
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hr⟩, hmf⟩; exact ⟨hr, hmf⟩
      · rintro ⟨hr, hmf⟩
        have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hr1 : r ≠ 1 := by intro h; subst h; simp at hmf; omega
        exact ⟨⟨hr1, hr⟩, hmf⟩
    · intro r hr
      rw [Finset.mem_erase] at hr
      exact minFac_mem_okPrimes hr.2 hr.1
  have hFeq : Dilation46.F n = 1 + ∑ p ∈ okPrimes n, lpSum n p := by
    rw [hF_ok, hsplit, f_one, hfib]
  have hle : |Dilation46.F n| ≤ lpCost n := by
    rw [hFeq]; unfold lpCost
    calc |1 + ∑ p ∈ okPrimes n, lpSum n p|
        ≤ |1| + |∑ p ∈ okPrimes n, lpSum n p| := abs_add_le _ _
      _ ≤ 1 + ∑ p ∈ okPrimes n, |lpSum n p| := by
          rw [abs_one]; linarith [Finset.abs_sum_le_sum_abs (lpSum n) (okPrimes n)]
  exact ⟨hFeq, hle⟩

/-- 2. Hard unconditional prime-tail lower bound:
    Every allowed prime p ∈ (√n, n] forms a singleton bucket {p} with |lpSum n p| = 1,
    so lpCost n ≥ 1 + #{ok primes p ∈ (√n, n]} (cannot beat π_ok(n) - π_ok(√n) ~ n / log n)! -/
theorem lpCost_ge_prime_tail (n : ℕ) :
    1 + (((Finset.Ioc (Nat.sqrt n) n).filter (fun p => Nat.Prime p ∧ Dilation46.ok p)).card : ℝ) ≤
      lpCost n := by
  set tailP := (Finset.Ioc (Nat.sqrt n) n).filter (fun p => Nat.Prime p ∧ Dilation46.ok p)
  have hsub : tailP ⊆ okPrimes n := by
    intro p hp
    simp only [tailP, okPrimes, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.2.1.two_le, hp.1.2⟩, hp.2⟩
  have hunit : ∀ p ∈ tailP, |lpSum n p| = 1 := by
    intro p hp
    simp only [tailP, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hbuck : lpBucket n p = {p} := by
      ext r
      simp only [lpBucket, okSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨hr1, hrn⟩, hok⟩, hmf⟩
        have hpdvd : p ∣ r := hmf ▸ Nat.minFac_dvd r
        rcases hpdvd with ⟨m, rfl⟩
        by_cases hm1 : m = 1
        · simp [hm1]
        · have hm_pos : 0 < m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hr1
            exact absurd hr1 (by norm_num)
          have hpm : p ≤ m := by
            have hmf_m : p ≤ m.minFac := by
              have hmd : m.minFac ∣ p * m := dvd_mul_of_dvd_right (Nat.minFac_dvd m) p
              have hpmf : (p * m).minFac ≤ m.minFac :=
                Nat.minFac_le_of_dvd (Nat.minFac_prime hm1).two_le hmd
              omega
            exact hmf_m.trans (Nat.minFac_le hm_pos)
          have hpp : p * p ≤ n := (Nat.mul_le_mul_left p hpm).trans hrn
          have hle_sq : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr hpp
          omega
      · rintro rfl
        exact ⟨⟨⟨by linarith [hp.2.1.two_le], hp.1.2⟩, hp.2.2⟩, hp.2.1.minFac_eq⟩
    unfold lpSum; rw [hbuck, Finset.sum_singleton]
    unfold Dilation46.f; rw [ite_eq_left hp.2.2]
    have hcop6 : Nat.Coprime p 6 := hp.2.2.2.coprime_dvd_right (by decide : 6 ∣ 30 * 91 * 209)
    have hcop5 : Nat.Coprime p 5 := hp.2.2.2.coprime_dvd_right (by decide : 5 ∣ 30 * 91 * 209)
    have hchi_ne : chi.val p ≠ 0 := chi_ne_zero_of_cop5 hcop5
    unfold term
    rw [ite_eq_left hcop6, ArithmeticFunction.moebius_apply_prime hp.2.1, abs_mul]
    have hca : |(chi.val p : ℝ)| = 1 := by
      rcases chi.val_cases p with h | h | h
      · exact absurd h hchi_ne
      · simp [h]
      · simp [h]
    simp [hca]
  unfold lpCost
  have hsum_le : ∑ p ∈ tailP, |lpSum n p| ≤ ∑ p ∈ okPrimes n, |lpSum n p| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hsum_eq : ∑ p ∈ tailP, |lpSum n p| = (tailP.card : ℝ) := by
    rw [Finset.sum_congr rfl hunit]; simp
  linarith

/-- 3. Disjoint allowed prime pairs for Dilation46.F (chi5, coprime to 30*91*209, a < b). -/
structure ValidAdmPairs (P : List (ℕ × ℕ)) : Prop where
  nodup : (allPrimes P).Nodup
  primes : ∀ p ∈ allPrimes P, Nat.Prime p ∧ Nat.Coprime p (30 * 91 * 209)
  opp : ∀ ab ∈ P, chi.val ab.1 = -chi.val ab.2 ∧ ab.1 < ab.2

lemma validAdm_to_validPairs {P : List (ℕ × ℕ)} (hv : ValidAdmPairs P) : ValidPairs chi P where
  nodup := hv.nodup
  primes := fun p hp =>
    let ⟨hpr, hcop⟩ := hv.primes p hp
    ⟨hpr, hcop.coprime_dvd_right (by decide : 6 ∣ 30 * 91 * 209)⟩
  opp := fun ab hab => by
    have hcop1 : Nat.Coprime ab.1 (30 * 91 * 209) :=
      (hv.primes ab.1 (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩)).2
    have hne1 : chi.val ab.1 ≠ 0 :=
      chi_ne_zero_of_cop5 (hcop1.coprime_dvd_right (by decide : 5 ∣ 30 * 91 * 209))
    have heq := (hv.opp ab hab).1
    exact ⟨hne1, by omega⟩

lemma ok_to_isLive {r : ℕ} (hok : Dilation46.ok r) : isLive chi r :=
  ⟨hok.1, hok.2.coprime_dvd_right (by decide : 6 ∣ 30 * 91 * 209),
   chi_ne_zero_of_cop5 (hok.2.coprime_dvd_right (by decide : 5 ∣ 30 * 91 * 209))⟩

/-- Prefix swap map on [1, n]: leaves unmatched if swap exceeds n (one-sided upward leakage only!). -/
def prefixSwapMap (P : List (ℕ × ℕ)) (n r : ℕ) : Option ℕ :=
  match firstHit P r with
  | none => none
  | some ab =>
    let m := swapPair ab r
    if 1 ≤ m ∧ m ≤ n then some m else none

def prefixUnhit (P : List (ℕ × ℕ)) (n : ℕ) : Finset ℕ :=
  (okSet n).filter fun r => (firstHit P r).isNone

def prefixLeak (P : List (ℕ × ℕ)) (n : ℕ) : Finset ℕ :=
  (okSet n).filter fun r => (firstHit P r).isSome ∧ (prefixSwapMap P n r).isNone

def prefixMatched (P : List (ℕ × ℕ)) (n : ℕ) : Finset ℕ :=
  (okSet n).filter fun r => (prefixSwapMap P n r).isSome

def prefixInvFun (P : List (ℕ × ℕ)) (n r : ℕ) : ℕ :=
  (prefixSwapMap P n r).getD r

lemma swapPair_ok {P : List (ℕ × ℕ)} (hv : ValidAdmPairs P) {r : ℕ} (hok : Dilation46.ok r)
    {ab : ℕ × ℕ} (hfh : firstHit P r = some ab) :
    Dilation46.ok (swapPair ab r) := by
  have hv' := validAdm_to_validPairs hv
  have hprops := firstHit_swap_props hv' (ok_to_isLive hok) hfh
  obtain ⟨hab_mem, hab_xor⟩ := firstHit_mem hfh
  have hca : Nat.Coprime ab.1 (30 * 91 * 209) :=
    (hv.primes ab.1 (List.mem_flatMap.mpr ⟨ab, hab_mem, by simp⟩)).2
  have hcb : Nat.Coprime ab.2 (30 * 91 * 209) :=
    (hv.primes ab.2 (List.mem_flatMap.mpr ⟨ab, hab_mem, by simp⟩)).2
  refine ⟨hprops.1.1, ?_⟩
  unfold swapPair
  split_ifs with h1
  · exact (hok.2.coprime_dvd_left (Nat.div_dvd_of_dvd h1)).mul_left hcb
  · have h2 : ab.2 ∣ r := by
      by_contra hnb; exact hab_xor (propext ⟨fun h => absurd h h1, fun h => absurd h hnb⟩)
    exact (hok.2.coprime_dvd_left (Nat.div_dvd_of_dvd h2)).mul_left hca

/-- 4. Exact prefix first-hit involution cancellation, signed residual split, and arithmetic cost bound! -/
theorem prefixSwap_exact_cancel (P : List (ℕ × ℕ)) (hv : ValidAdmPairs P) (n : ℕ) :
    (∑ r ∈ prefixMatched P n, Dilation46.f r = 0) ∧
    (Dilation46.F n =
      (∑ r ∈ prefixUnhit P n, Dilation46.f r) + (∑ r ∈ prefixLeak P n, Dilation46.f r)) ∧
    (|Dilation46.F n| ≤ ((prefixUnhit P n).card : ℝ) + ((prefixLeak P n).card : ℝ)) ∧
    ((prefixMatched P n).card + (prefixUnhit P n).card + (prefixLeak P n).card = (okSet n).card) := by
  have hv' := validAdm_to_validPairs hv
  have hmatch_zero : ∑ r ∈ prefixMatched P n, Dilation46.f r = 0 := by
    apply sum_involution_neg (f := prefixInvFun P n)
    · intro r hr
      simp only [prefixMatched, Finset.mem_filter] at hr ⊢
      rcases hr with ⟨hok_mem, hsome⟩
      have hok_r : Dilation46.ok r := (Finset.mem_filter.mp hok_mem).2
      have hbd_r := Finset.mem_Icc.mp (Finset.mem_filter.mp hok_mem).1
      unfold prefixSwapMap at hsome
      cases hfh : firstHit P r with
      | none => simp [hfh] at hsome
      | some ab =>
        simp only [hfh] at hsome
        split_ifs at hsome with hbd
        · have hin : prefixInvFun P n r = swapPair ab r := by simp [prefixInvFun, prefixSwapMap, hfh, hbd]
          rw [hin]
          obtain ⟨_, _, hfh', hback, _⟩ := firstHit_swap_props hv' (ok_to_isLive hok_r) hfh
          refine ⟨?_, ?_⟩
          · simp only [okSet, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨hbd, swapPair_ok hv hok_r hfh⟩
          · simp [prefixSwapMap, hfh', hback, hbd_r.1, hbd_r.2]
        · simp at hsome
    · intro r hr
      simp only [prefixMatched, Finset.mem_filter] at hr
      rcases hr with ⟨hok_mem, hsome⟩
      have hok_r : Dilation46.ok r := (Finset.mem_filter.mp hok_mem).2
      have hbd_r := Finset.mem_Icc.mp (Finset.mem_filter.mp hok_mem).1
      unfold prefixSwapMap at hsome
      cases hfh : firstHit P r with
      | none => simp [hfh] at hsome
      | some ab =>
        simp only [hfh] at hsome
        split_ifs at hsome with hbd
        · have hin : prefixInvFun P n r = swapPair ab r := by simp [prefixInvFun, prefixSwapMap, hfh, hbd]
          rw [hin]
          obtain ⟨_, _, hfh', hback, _⟩ := firstHit_swap_props hv' (ok_to_isLive hok_r) hfh
          simp [prefixInvFun, prefixSwapMap, hfh', hback, hbd_r.1, hbd_r.2]
        · simp at hsome
    · intro r hr
      simp only [prefixMatched, Finset.mem_filter] at hr
      rcases hr with ⟨hok_mem, hsome⟩
      have hok_r : Dilation46.ok r := (Finset.mem_filter.mp hok_mem).2
      unfold prefixSwapMap at hsome
      cases hfh : firstHit P r with
      | none => simp [hfh] at hsome
      | some ab =>
        simp only [hfh] at hsome
        split_ifs at hsome with hbd
        · have hin : prefixInvFun P n r = swapPair ab r := by simp [prefixInvFun, prefixSwapMap, hfh, hbd]
          rw [hin]
          have hok' := swapPair_ok hv hok_r hfh
          unfold Dilation46.f
          rw [ite_eq_left hok', ite_eq_left hok_r]
          exact (firstHit_swap_props hv' (ok_to_isLive hok_r) hfh).2.2.2.2
        · simp at hsome
  have hdisj_ul : Disjoint (prefixUnhit P n) (prefixLeak P n) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [prefixUnhit, prefixLeak, Finset.mem_filter] at h1 h2
    cases h : firstHit P r <;> simp [h] at h1 h2
  have hdisj_ulm : Disjoint (prefixUnhit P n ∪ prefixLeak P n) (prefixMatched P n) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_union, prefixUnhit, prefixLeak, prefixMatched, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hnone⟩ | ⟨_, _, hnone⟩
    · simp only [prefixSwapMap, Option.isNone_iff_eq_none.mp hnone] at h2; simp at h2
    · rw [Option.isNone_iff_eq_none.mp hnone] at h2; simp at h2
  have hunion : (prefixUnhit P n ∪ prefixLeak P n) ∪ prefixMatched P n = okSet n := by
    ext r
    simp only [Finset.mem_union, prefixUnhit, prefixLeak, prefixMatched, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hr
      cases hfh : firstHit P r with
      | none => exact Or.inl (Or.inl ⟨hr, by simp⟩)
      | some ab =>
        cases hsm : prefixSwapMap P n r with
        | none => exact Or.inl (Or.inr ⟨hr, by simp, by simp⟩)
        | some m => exact Or.inr ⟨hr, by simp⟩
  have hF_ok : Dilation46.F n = ∑ r ∈ okSet n, Dilation46.f r := by
    unfold Dilation46.F okSet; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _; unfold Dilation46.f; split_ifs <;> rfl
  have hFsplit : Dilation46.F n =
      (∑ r ∈ prefixUnhit P n, Dilation46.f r) + (∑ r ∈ prefixLeak P n, Dilation46.f r) := by
    rw [hF_ok, ← hunion, Finset.sum_union hdisj_ulm, Finset.sum_union hdisj_ul, hmatch_zero, add_zero]
  have hf_le : ∀ r, |Dilation46.f r| ≤ 1 := by
    intro r; unfold Dilation46.f; split_ifs
    · unfold term; split_ifs
      · rw [abs_mul]
        have hm : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
          have hz : |ArithmeticFunction.moebius r| ≤ 1 := by
            by_cases hsq : Squarefree r
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
              rcases Nat.even_or_odd (ArithmeticFunction.cardFactors r) with ⟨k, hk⟩ | ⟨k, hk⟩
              · rw [hk]; simp
              · rw [hk]; simp [pow_succ]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
          exact_mod_cast hz
        have hc : |(chi.val r : ℝ)| ≤ 1 := by
          rcases chi.val_cases r with h | h | h <;> simp [h]
        nlinarith [abs_nonneg (ArithmeticFunction.moebius r : ℝ), abs_nonneg (chi.val r : ℝ)]
      · norm_num
    · norm_num
  have hbound : |Dilation46.F n| ≤ ((prefixUnhit P n).card : ℝ) + ((prefixLeak P n).card : ℝ) := by
    rw [hFsplit]
    have h1 : |∑ r ∈ prefixUnhit P n, Dilation46.f r| ≤ ((prefixUnhit P n).card : ℝ) := by
      calc |∑ r ∈ prefixUnhit P n, Dilation46.f r|
          ≤ ∑ r ∈ prefixUnhit P n, |Dilation46.f r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ prefixUnhit P n, (1 : ℝ) := Finset.sum_le_sum fun r _ => hf_le r
        _ = ((prefixUnhit P n).card : ℝ) := by simp
    have h2 : |∑ r ∈ prefixLeak P n, Dilation46.f r| ≤ ((prefixLeak P n).card : ℝ) := by
      calc |∑ r ∈ prefixLeak P n, Dilation46.f r|
          ≤ ∑ r ∈ prefixLeak P n, |Dilation46.f r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ prefixLeak P n, (1 : ℝ) := Finset.sum_le_sum fun r _ => hf_le r
        _ = ((prefixLeak P n).card : ℝ) := by simp
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hcard : (prefixMatched P n).card + (prefixUnhit P n).card + (prefixLeak P n).card =
      (okSet n).card := by
    have hc1 := Finset.card_union_of_disjoint hdisj_ulm
    have hc2 := Finset.card_union_of_disjoint hdisj_ul
    rw [hunion] at hc1; omega
  exact ⟨hmatch_zero, hFsplit, hbound, hcard⟩

/-- 5. One-sided upward leakage characterization: downward swaps b → a NEVER leak out of [1, n]! -/
theorem prefixLeak_only_upward {P : List (ℕ × ℕ)} (hv : ValidAdmPairs P) {n r a b : ℕ}
    (hr : r ∈ okSet n) (hfh : firstHit P r = some (a, b)) :
    r ∈ prefixLeak P n ↔ a ∣ r ∧ n < (r / a) * b := by
  have hbd := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
  obtain ⟨hab_mem, hab_xor⟩ := firstHit_mem hfh
  have hab_lt : a < b := (hv.opp (a, b) hab_mem).2
  have ha_pr : Nat.Prime a := (hv.primes a (List.mem_flatMap.mpr ⟨(a, b), hab_mem, by simp⟩)).1
  have hb_pr : Nat.Prime b := (hv.primes b (List.mem_flatMap.mpr ⟨(a, b), hab_mem, by simp⟩)).1
  have hswap_pos : 1 ≤ swapPair (a, b) r := by
    unfold swapPair; split_ifs with h1
    · have hdiv_pos : 1 ≤ r / a := Nat.div_pos (Nat.le_of_dvd (by omega) h1) ha_pr.pos
      have hdiv_ne : r / a ≠ 0 := Nat.ne_of_gt hdiv_pos
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hdiv_ne hb_pr.ne_zero)
    · have h2 : b ∣ r := by by_contra hnb; exact hab_xor (propext ⟨fun h => absurd h h1, fun h => absurd h hnb⟩)
      have hdiv_pos : 1 ≤ r / b := Nat.div_pos (Nat.le_of_dvd (by omega) h2) hb_pr.pos
      have hdiv_ne : r / b ≠ 0 := Nat.ne_of_gt hdiv_pos
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hdiv_ne ha_pr.ne_zero)
  unfold prefixLeak
  rw [Finset.mem_filter]
  simp only [hr, true_and, hfh, Option.isSome_some]
  unfold prefixSwapMap
  rw [hfh]
  dsimp only
  by_cases h1 : a ∣ r
  · have hsp : swapPair (a, b) r = (r / a) * b := by unfold swapPair; rw [ite_eq_left h1]
    rw [hsp] at hswap_pos ⊢
    by_cases hle : (r / a) * b ≤ n
    · simp [hswap_pos, hle, h1]
    · simp [hswap_pos, hle, h1]; omega
  · have h2 : b ∣ r := by by_contra hnb; exact hab_xor (propext ⟨fun h => absurd h h1, fun h => absurd h hnb⟩)
    have hsp : swapPair (a, b) r = (r / b) * a := by unfold swapPair; rw [ite_eq_right h1]
    have hdown : (r / b) * a ≤ n := by
      have hmul : (r / b) * b = r := Nat.div_mul_cancel h2
      have hle : (r / b) * a ≤ (r / b) * b := Nat.mul_le_mul_left _ (le_of_lt hab_lt)
      omega
    rw [hsp] at hswap_pos ⊢
    simp [hswap_pos, hdown, h1]

/-- 6. Prefix leakage is monotone under appending (permanent fixed-head leakage floor!). -/
theorem prefixLeak_monotone_append (P₁ P₂ : List (ℕ × ℕ)) (n : ℕ) :
    prefixLeak P₁ n ⊆ prefixLeak (P₁ ++ P₂) n ∧
    prefixUnhit (P₁ ++ P₂) n ⊆ prefixUnhit P₁ n := by
  constructor
  · intro r hr
    simp only [prefixLeak, Finset.mem_filter] at hr ⊢
    rcases hr with ⟨hok, hsome, hnone⟩
    have hfh := firstHit_append_of_isSome (P₁ := P₁) (P₂ := P₂) hsome
    refine ⟨hok, by rw [hfh]; exact hsome, ?_⟩
    unfold prefixSwapMap at hnone ⊢
    rw [hfh]; exact hnone
  · intro r hr
    simp only [prefixUnhit, Finset.mem_filter] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have hnone : firstHit (P₁ ++ P₂) r = none := Option.isNone_iff_eq_none.mp hr.2
    cases h1 : firstHit P₁ r with
    | none => simp
    | some ab =>
      have hsome : (firstHit P₁ r).isSome = true := by simp [h1]
      have hfh := firstHit_append_of_isSome (P₁ := P₁) (P₂ := P₂) hsome
      rw [h1] at hfh; rw [hfh] at hnone; cases hnone

/-- 7. Explicit elementary strict-loss arithmetic estimate for a single valid allowed pair (a, b):
    |F n| ≤ #(okSet n) - 2 * #{m ≤ n/b : ok m ∧ coprime m (a*b)}, instantiated on [(17, 29)]! -/
theorem single_pair_strict_loss (a b : ℕ) (hv : ValidAdmPairs [(a, b)]) (n : ℕ) :
    let base := (Finset.Icc 1 (n / b)).filter fun m => Dilation46.ok m ∧ Nat.Coprime m (a * b)
    2 * base.card ≤ (prefixMatched [(a, b)] n).card ∧
    |Dilation46.F n| ≤ ((okSet n).card : ℝ) - 2 * (base.card : ℝ) := by
  intro base
  have hab_lt : a < b := (hv.opp (a, b) (by simp)).2
  have ha_pr : Nat.Prime a := (hv.primes a (by simp [allPrimes])).1
  have hb_pr : Nat.Prime b := (hv.primes b (by simp [allPrimes])).1
  have ha_cop : Nat.Coprime a (30 * 91 * 209) := (hv.primes a (by simp [allPrimes])).2
  have hb_cop : Nat.Coprime b (30 * 91 * 209) := (hv.primes b (by simp [allPrimes])).2
  have hab_ne : a ≠ b := ne_of_lt hab_lt
  have hba_cop : Nat.Coprime a b := (Nat.coprime_primes ha_pr hb_pr).mpr hab_ne
  let imgA := base.image (fun m => a * m)
  let imgB := base.image (fun m => b * m)
  have hinjA : Set.InjOn (fun m => a * m) base := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha_pr.pos h
  have hinjB : Set.InjOn (fun m => b * m) base := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hb_pr.pos h
  have hdisj : Disjoint imgA imgB := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨m₂, hm₂, heq⟩
    have hm₂_cop : Nat.Coprime m₂ a := ((Finset.mem_filter.mp hm₂).2.2).coprime_dvd_right (dvd_mul_right a b)
    have ha_dvd : a ∣ b * m₂ := ⟨m₁, heq⟩
    have ha_dvd_m₂ : a ∣ m₂ := hba_cop.dvd_of_dvd_mul_left ha_dvd
    have h1 := Nat.dvd_gcd ha_dvd_m₂ dvd_rfl
    rw [hm₂_cop.gcd_eq_one] at h1
    exact ha_pr.not_isUnit (isUnit_of_dvd_one h1)
  have hsubA : imgA ⊆ prefixMatched [(a, b)] n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    simp only [base, Finset.mem_filter, Finset.mem_Icc] at hm
    have hma : Nat.Coprime m a := hm.2.2.coprime_dvd_right (dvd_mul_right a b)
    have hmb : Nat.Coprime m b := hm.2.2.coprime_dvd_right (dvd_mul_left b a)
    have ha_dvd : a ∣ a * m := dvd_mul_right a m
    have hnb_dvd : ¬ b ∣ a * m := fun h => by
      have hbm : b ∣ m := hba_cop.symm.dvd_of_dvd_mul_left h
      have h1 := Nat.dvd_gcd hbm dvd_rfl
      rw [hmb.gcd_eq_one] at h1
      exact hb_pr.not_isUnit (isUnit_of_dvd_one h1)
    have hbm_le : b * m ≤ n := by
      have h1 : m * b ≤ n := (Nat.le_div_iff_mul_le hb_pr.pos).mp hm.1.2
      linarith
    have ham_le : a * m ≤ n := by nlinarith [hm.1.1]
    have hfh : firstHit [(a, b)] (a * m) = some (a, b) := by
      simp [firstHit, ha_dvd, hnb_dvd]
    have hsp : swapPair (a, b) (a * m) = m * b := by
      unfold swapPair; rw [ite_eq_left ha_dvd, Nat.mul_div_cancel_left m ha_pr.pos]
    simp only [prefixMatched, okSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨⟨by nlinarith [ha_pr.two_le, hm.1.1], ham_le⟩,
        (Nat.squarefree_mul hma.symm).mpr ⟨ha_pr.squarefree, hm.2.1.1⟩,
        ha_cop.mul_left hm.2.1.2⟩, ?_⟩
    unfold prefixSwapMap; rw [hfh]; dsimp only; rw [hsp]
    have hmb_pos : 1 ≤ m * b := by nlinarith [hb_pr.two_le, hm.1.1]
    simp [hmb_pos, show m * b ≤ n by linarith]
  have hsubB : imgB ⊆ prefixMatched [(a, b)] n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    simp only [base, Finset.mem_filter, Finset.mem_Icc] at hm
    have hma : Nat.Coprime m a := hm.2.2.coprime_dvd_right (dvd_mul_right a b)
    have hmb : Nat.Coprime m b := hm.2.2.coprime_dvd_right (dvd_mul_left b a)
    have hb_dvd : b ∣ b * m := dvd_mul_right b m
    have hna_dvd : ¬ a ∣ b * m := fun h => by
      have ham : a ∣ m := hba_cop.dvd_of_dvd_mul_left h
      have h1 := Nat.dvd_gcd ham dvd_rfl
      rw [hma.gcd_eq_one] at h1
      exact ha_pr.not_isUnit (isUnit_of_dvd_one h1)
    have hbm_le : b * m ≤ n := by
      have h1 : m * b ≤ n := (Nat.le_div_iff_mul_le hb_pr.pos).mp hm.1.2
      linarith
    have ham_le : m * a ≤ n := by nlinarith [hm.1.1]
    have hfh : firstHit [(a, b)] (b * m) = some (a, b) := by
      simp [firstHit, hna_dvd, hb_dvd]
    have hsp : swapPair (a, b) (b * m) = m * a := by
      unfold swapPair; rw [ite_eq_right hna_dvd, Nat.mul_div_cancel_left m hb_pr.pos]
    simp only [prefixMatched, okSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨⟨by nlinarith [hb_pr.two_le, hm.1.1], hbm_le⟩,
        (Nat.squarefree_mul hmb.symm).mpr ⟨hb_pr.squarefree, hm.2.1.1⟩,
        hb_cop.mul_left hm.2.1.2⟩, ?_⟩
    unfold prefixSwapMap; rw [hfh]; dsimp only; rw [hsp]
    have hma_pos : 1 ≤ m * a := by nlinarith [ha_pr.two_le, hm.1.1]
    simp [hma_pos, ham_le]
  have h2le : 2 * base.card ≤ (prefixMatched [(a, b)] n).card := by
    have hsub : imgA ∪ imgB ⊆ prefixMatched [(a, b)] n := Finset.union_subset hsubA hsubB
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinjA,
        Finset.card_image_of_injOn hinjB] at hc
    omega
  obtain ⟨_, _, hFbd, hpart⟩ := prefixSwap_exact_cancel [(a, b)] hv n
  have hcast_part : ((prefixMatched [(a, b)] n).card : ℝ) + ((prefixUnhit [(a, b)] n).card : ℝ) +
      ((prefixLeak [(a, b)] n).card : ℝ) = ((okSet n).card : ℝ) := by exact_mod_cast hpart
  have hcast_2le : 2 * (base.card : ℝ) ≤ ((prefixMatched [(a, b)] n).card : ℝ) := by exact_mod_cast h2le
  exact ⟨h2le, by linarith⟩

theorem validAdm_17_29 : ValidAdmPairs [(17, 29)] where
  nodup := by decide
  primes := by
    intro p hp
    simp only [allPrimes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
  opp := by
    intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    subst hab
    exact ⟨by decide, by norm_num⟩

theorem strict_loss_17_29 (n : ℕ) :
    |Dilation46.F n| ≤ ((okSet n).card : ℝ) -
      2 * (((Finset.Icc 1 (n / 29)).filter fun m => Dilation46.ok m ∧ Nat.Coprime m (17 * 29)).card : ℝ) :=
  (single_pair_strict_loss 17 29 validAdm_17_29 n).2

#print axioms F_eq_one_add_sum_leastPrime
#print axioms lpCost_ge_prime_tail
#print axioms prefixSwap_exact_cancel
#print axioms prefixLeak_only_upward
#print axioms prefixLeak_monotone_append
#print axioms single_pair_strict_loss
#print axioms strict_loss_17_29

end
end FilteredPrefixInvolution
