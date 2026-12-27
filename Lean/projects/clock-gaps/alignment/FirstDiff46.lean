import Cube45

open Rect43 Finset Shift44 Cube45 ArithmeticFunction
open scoped Classical

namespace FirstDiff46

noncomputable section

/-- Symmetric difference of horizontal row-product prime supports sig t u and sig t v. -/
def diffSet (t u v : ℕ) : Finset ℕ :=
  symmDiff (sig t u) (sig t v)

/-- Least prime in the symmetric difference of sig t u and sig t v (0 if empty). -/
def firstDiff (t u v : ℕ) : ℕ :=
  if h : (diffSet t u v).Nonempty then (diffSet t u v).min' h else 0

lemma diffSet_symm (t u v : ℕ) : diffSet t u v = diffSet t v u :=
  symmDiff_comm _ _

theorem firstDiff_symm (t u v : ℕ) : firstDiff t u v = firstDiff t v u := by
  simp only [firstDiff, diffSet_symm]

theorem diffSet_nonempty {L g t u v : ℕ} (hu : u ∈ band L g t) (hv : v ∈ band L g t)
    (hne : u ≠ v) : (diffSet t u v).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  exact Cube45.distinct hu hv hne (symmDiff_eq_bot.mp h)

theorem firstDiff_mem {L g t u v : ℕ} (hu : u ∈ band L g t) (hv : v ∈ band L g t)
    (hne : u ≠ v) : firstDiff t u v ∈ diffSet t u v := by
  have h := diffSet_nonempty hu hv hne
  unfold firstDiff
  rw [dite_eq_left h]
  exact min'_mem _ h

theorem firstDiff_le {L g t u v p : ℕ} (hu : u ∈ band L g t) (hv : v ∈ band L g t)
    (hne : u ≠ v) (hp : p ∈ diffSet t u v) : firstDiff t u v ≤ p := by
  have h := diffSet_nonempty hu hv hne
  unfold firstDiff
  rw [dite_eq_left h]
  exact min'_le _ _ hp

/-- Every element of diffSet t u v is a prime ≥ 5 when u, v ∈ band L g t. -/
theorem firstDiff_prime_ge_five {L g t u v : ℕ} (hu : u ∈ band L g t) (hv : v ∈ band L g t)
    (hne : u ≠ v) : Nat.Prime (firstDiff t u v) ∧ 5 ≤ firstDiff t u v := by
  have hmem := firstDiff_mem hu hv hne
  have hnot23 : ∀ w ∈ band L g t, ∀ p ∈ sig t w, Nat.Prime p ∧ 5 ≤ p := by
    intro w hw p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ w * (w + t) := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    have he := (mem_filter.mp ha).2.2.2.2
    have hc6 : (a / g * (a / g + t)).Coprime (6 * g) :=
      he.2.2.1.mul_left he.2.2.2.1
    have hnot2 : p ≠ 2 := by
      rintro rfl
      have h2 := Nat.dvd_gcd hdvd (show 2 ∣ 6 * g from dvd_mul_of_dvd_left (by decide) g)
      rw [hc6] at h2; omega
    have hnot3 : p ≠ 3 := by
      rintro rfl
      have h3 := Nat.dvd_gcd hdvd (show 3 ∣ 6 * g from dvd_mul_of_dvd_left (by decide) g)
      rw [hc6] at h3; omega
    have hnot4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hpr
    exact ⟨hpr, by have := hpr.two_le; omega⟩
  rcases Finset.mem_symmDiff.mp hmem with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hnot23 u hu _ h1
  · exact hnot23 v hv _ h2

/-- A prime dividing L cannot distinguish two starts u and u + d*L in the same fiber. -/
theorem firstDiff_not_dvd_L {L g t u d : ℕ} (hu : u ∈ band L g t) (hv : u + d * L ∈ band L g t)
    (hne : u ≠ u + d * L) : ¬ (firstDiff t u (u + d * L) ∣ L) := by
  intro hdiv
  have hmem := firstDiff_mem hu hv hne
  set p := firstDiff t u (u + d * L)
  have hpr : Nat.Prime p := (firstDiff_prime_ge_five hu hv hne).1
  have hne_u : u * (u + t) ≠ 0 := (horizontal hu).ne_zero
  have hne_v : (u + d * L) * (u + d * L + t) ≠ 0 := (horizontal hv).ne_zero
  have hiff : p ∣ u * (u + t) ↔ p ∣ (u + d * L) * (u + d * L + t) := by
    have h1 : p ∣ u ↔ p ∣ u + d * L := by
      rw [Nat.dvd_add_left (dvd_mul_of_dvd_right hdiv d)]
    have h2 : p ∣ u + t ↔ p ∣ u + d * L + t := by
      rw [show u + d * L + t = (u + t) + d * L by omega,
          Nat.dvd_add_left (dvd_mul_of_dvd_right hdiv d)]
    rw [hpr.dvd_mul, hpr.dvd_mul, h1, h2]
  rcases Finset.mem_symmDiff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (Nat.mem_primeFactors.mpr ⟨hpr, hiff.mp (Nat.dvd_of_mem_primeFactors h1), hne_v⟩)
  · exact h2 (Nat.mem_primeFactors.mpr ⟨hpr, hiff.mpr (Nat.dvd_of_mem_primeFactors h1), hne_u⟩)

/-- Signed rectangle slice for first distinguishing prime p inside window A. -/
def sliceR (A : Finset ℕ) (t p : ℕ) : ℤ :=
  ∑ u ∈ A, ∑ v ∈ (A.erase u).filter (fun v => firstDiff t u v = p),
    pairWeight t u * pairWeight t v

/-- Exact disjoint partition of off-diagonal rectangle sum by first distinguishing prime. -/
theorem firstDiff_partition_eq_off {L g t : ℕ} (A P : Finset ℕ)
    (ha : A ⊆ band L g t) (hp : ∀ u ∈ A, sig t u ⊆ P) :
    ∑ p ∈ P, sliceR A t p = off A (pairWeight t) := by
  unfold sliceR off
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  exact Finset.sum_fiberwise_of_maps_to (s := A.erase u) (t := P) (g := fun v => firstDiff t u v) (f := fun v => pairWeight t u * pairWeight t v) (by
    intro v hv
    have hvA : v ∈ A := Finset.mem_of_mem_erase hv
    have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    have hmem := firstDiff_mem (ha hu) (ha hvA) hne
    rcases Finset.mem_symmDiff.mp hmem with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hp u hu h1
    · exact hp v hvA h2)


/-- Exact energy decomposition: (∑ v_t)^2 = #A + ∑_{p ∈ P} sliceR A t p. -/
theorem energy_eq_card_add_sum_sliceR {L g t : ℕ} (A P : Finset ℕ)
    (ha : A ⊆ band L g t) (hp : ∀ u ∈ A, sig t u ⊆ P) :
    (∑ u ∈ A, pairWeight t u)^2 = (A.card : ℤ) + ∑ p ∈ P, sliceR A t p := by
  rw [Rect43.expand A (pairWeight t), firstDiff_partition_eq_off A P ha hp]
  congr 1
  have hsq : ∀ u ∈ A, pairWeight t u ^ 2 = 1 := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (ha hu)
    have he := (mem_filter.mp hx).2.2.2.2
    simp only [pairWeight, mul_pow, moebius_sq, he.1, he.2.1, ↓reduceIte, one_mul]
  rw [Finset.sum_congr rfl hsq]
  simp

/-- Unconditional positivity of every large first-distinguishing-prime rectangle:
    if u, v ∈ band L g t are distinct and 8 * L^4 ≤ g * (firstDiff t u v)^2 (and 0 < g, 3 ≤ L),
    then u(u+t) and v(v+t) must have the EXACT SAME number of prime factors, so
    pairWeight t u * pairWeight t v = 1 identically. -/
theorem large_firstDiff_positive {L g t u v : ℕ} (hg : 0 < g)
    (hu : u ∈ band L g t) (hv : v ∈ band L g t) (hne : u ≠ v)
    (hbig : 8 * L^4 ≤ g * (firstDiff t u v)^2) :
    pairWeight t u * pairWeight t v = 1 := by
  set p := firstDiff t u v
  have hp5 : 5 ≤ p := (firstDiff_prime_ge_five hu hv hne).2
  -- Extract bounds L^4 / g ≤ u, u+t < 2*L^4 / g (in fact g*u ∈ [L^4, 2*L^4) and g*(u+t) < 2*L^4)
  have hbounds : ∀ w ∈ band L g t, L^4 ≤ g * w ∧ g * (w + t) < 2 * L^4 ∧ Squarefree w ∧ Squarefree (w + t) ∧ w.Coprime (w + t) := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    have hm := mem_filter.mp ha
    have hIco := mem_Ico.mp hm.1
    have hdvd : g ∣ a := hm.2.1
    have hmul : g * (a / g) = a := Nat.mul_div_cancel' hdvd
    have hlt2 : a + g * t < 2 * L^4 := hm.2.2.1
    have he := hm.2.2.2.2
    refine ⟨by omega, by rw [Nat.mul_add, hmul]; exact hlt2, he.1, he.2.1, he.2.2.2.2⟩
  obtain ⟨hu_lo, hu_hi, hu_sq1, hu_sq2, hu_cop⟩ := hbounds u hu
  obtain ⟨hv_lo, hv_hi, hv_sq1, hv_sq2, hv_cop⟩ := hbounds v hv
  -- Define shared small primes S = sig t u ∩ (< p) = sig t v ∩ (< p)
  have hsame_lt : (sig t u).filter (· < p) = (sig t v).filter (· < p) := by
    ext q
    simp only [mem_filter]
    constructor <;> rintro ⟨hq, hlt⟩
    · refine ⟨?_, hlt⟩
      by_contra hnot
      have := firstDiff_le hu hv hne (Finset.mem_symmDiff.mpr (Or.inl ⟨hq, hnot⟩))
      omega
    · refine ⟨?_, hlt⟩
      by_contra hnot
      have := firstDiff_le hu hv hne (Finset.mem_symmDiff.mpr (Or.inr ⟨hq, hnot⟩))
      omega
  set Su := (sig t u).filter (· < p)
  set Lu := (sig t u).filter (p ≤ ·)
  set Lv := (sig t v).filter (p ≤ ·)
  have hdisj_u : Disjoint Su Lu := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hdisj_v : Disjoint Su Lv := by
    rw [hsame_lt]; exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hunion_u : Su ∪ Lu = sig t u := by ext x; simp only [Su, Lu, mem_union, mem_filter]; constructor <;> intro h <;> [rcases h with ⟨h,_⟩ | ⟨h,_⟩; exact (lt_or_ge x p).imp (fun hl => ⟨h, hl⟩) (fun hg => ⟨h, hg⟩)] <;> exact h
  have hunion_v : Su ∪ Lv = sig t v := by rw [hsame_lt]; ext x; simp only [Lv, mem_union, mem_filter]; constructor <;> intro h <;> [rcases h with ⟨h,_⟩ | ⟨h,_⟩; exact (lt_or_ge x p).imp (fun hl => ⟨h, hl⟩) (fun hg => ⟨h, hg⟩)] <;> exact h
  -- Factor u*(u+t) = m * Qu and v*(v+t) = m * Qv
  set m := ∏ q ∈ Su, q
  set Qu := ∏ q ∈ Lu, q
  set Qv := ∏ q ∈ Lv, q
  have hprod_u : m * Qu = u * (u + t) := by
    rw [← Finset.prod_union hdisj_u, hunion_u]
    exact Nat.prod_primeFactors_of_squarefree (horizontal hu)
  have hprod_v : m * Qv = v * (v + t) := by
    rw [← Finset.prod_union hdisj_v, hunion_v]
    exact Nat.prod_primeFactors_of_squarefree (horizontal hv)
  -- Each of Qu, Qv has cardinality ≤ 2 because p^2 ≥ 8*L^4/g > 2*L^4/g > u, u+t
  -- Actually: ∏_{q ∈ Lu} q = Qu, and every q ∈ Lu satisfies p ≤ q, so p^(Lu.card) ≤ Qu
  have hpow_le : ∀ (W : Finset ℕ), (∀ q ∈ W, p ≤ q) → p ^ W.card ≤ ∏ q ∈ W, q := by
    intro W
    induction W using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hW
      rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
      exact Nat.mul_le_mul (hW a (Finset.mem_insert_self a s)) (ih (fun q hq => hW q (Finset.mem_insert_of_mem hq)))
  have hQu_pow : p ^ Lu.card ≤ Qu := hpow_le Lu (fun q hq => (mem_filter.mp hq).2)
  have hQv_pow : p ^ Lv.card ≤ Qv := hpow_le Lv (fun q hq => (mem_filter.mp hq).2)
  -- Bound on Qu when Lu.card = 1: the single prime q divides u*(u+t) so q divides u or u+t, hence g*q < 2*L^4
  have hcard1_lt : ∀ w ∈ band L g t, ∀ (Lw : Finset ℕ), Lw ⊆ sig t w → Lw.card = 1 → g * (∏ q ∈ Lw, q) < 2 * L^4 := by
    intro w hw Lw hsub hcard
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard
    simp only [Finset.prod_singleton]
    have hqmem : q ∈ sig t w := hsub (Finset.mem_singleton_self q)
    have hpr : Nat.Prime q := Nat.prime_of_mem_primeFactors hqmem
    have hdvd : q ∣ w * (w + t) := Nat.dvd_of_mem_primeFactors hqmem
    obtain ⟨_, hw_hi, hw_sq1, hw_sq2, _⟩ := hbounds w hw
    have hw_pos : 0 < w := Nat.pos_of_ne_zero hw_sq1.ne_zero
    have hwt_pos : 0 < w + t := Nat.pos_of_ne_zero hw_sq2.ne_zero
    rcases hpr.dvd_mul.mp hdvd with h1 | h2
    · have hle : q ≤ w := Nat.le_of_dvd hw_pos h1
      calc g * q ≤ g * w := Nat.mul_le_mul_left g hle
        _ ≤ g * (w + t) := Nat.mul_le_mul_left g (Nat.le_add_right w t)
        _ < 2 * L^4 := hw_hi
    · have hle : q ≤ w + t := Nat.le_of_dvd hwt_pos h2
      exact lt_of_le_of_lt (Nat.mul_le_mul_left g hle) hw_hi
  -- Bound on Lu.card ≤ 2: if Lu.card ≥ 3 then g * u*(u+t) ... wait: each factor w, w+t has < 2 primes ≥ p since p^2 > w+t
  have hcard_le2 : ∀ w ∈ band L g t, ((sig t w).filter (p ≤ ·)).card ≤ 2 := by
    intro w hw
    obtain ⟨_, hw_hi, hw_sq1, hw_sq2, _⟩ := hbounds w hw
    have hsub : (sig t w).filter (p ≤ ·) ⊆ (w.primeFactors.filter (p ≤ ·)) ∪ ((w + t).primeFactors.filter (p ≤ ·)) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
      have hpr := Nat.prime_of_mem_primeFactors hq1
      have hdvd := Nat.dvd_of_mem_primeFactors hq1
      rcases hpr.dvd_mul.mp hdvd with h1 | h2
      · exact Finset.mem_union_left _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, h1, hw_sq1.ne_zero⟩, hq2⟩)
      · exact Finset.mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, h2, hw_sq2.ne_zero⟩, hq2⟩)
    have hone : ∀ z : ℕ, 0 < z → g * z < 2 * L^4 → (z.primeFactors.filter (p ≤ ·)).card ≤ 1 := by
      intro z hz hgz
      by_contra h2
      push Not at h2
      have hprod_le : p ^ (z.primeFactors.filter (p ≤ ·)).card ≤ z := by
        calc p ^ (z.primeFactors.filter (p ≤ ·)).card
            ≤ ∏ q ∈ z.primeFactors.filter (p ≤ ·), q := hpow_le _ (fun q hq => (mem_filter.mp hq).2)
          _ ≤ ∏ q ∈ z.primeFactors, q := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) (fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_le)
          _ ≤ z := Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd z)
      have hp2 : p ^ 2 ≤ z := le_trans (Nat.pow_le_pow_right (by omega) h2) hprod_le
      have hgp2 : g * p ^ 2 ≤ g * z := Nat.mul_le_mul_left g hp2
      omega
    have h1 := hone w (Nat.pos_of_ne_zero hw_sq1.ne_zero) (lt_of_le_of_lt (Nat.mul_le_mul_left g (Nat.le_add_right w t)) hw_hi)
    have h2 := hone (w + t) (Nat.pos_of_ne_zero hw_sq2.ne_zero) hw_hi
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hLu2 : Lu.card ≤ 2 := hcard_le2 u hu
  have hLv2 : Lv.card ≤ 2 := hcard_le2 v hv
  -- Now show Qu < 4 * Qv and Qv < 4 * Qu using m * Qu, m * Qv ∈ [L^8/g^2, 4*L^8/g^2)
  have hm_pos : 0 < m := Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos)
  have hratio_uv : Qu < 4 * Qv := by
    have h1 : g^2 * (m * Qu) < 4 * (g^2 * (m * Qv)) := by
      rw [hprod_u, hprod_v]
      have hLHS : g^2 * (u * (u + t)) < (2 * L^4) * (2 * L^4) := by
        have hu1 : g * u < 2 * L^4 := lt_of_le_of_lt (Nat.mul_le_mul_left g (Nat.le_add_right u t)) hu_hi
        have : (g * u) * (g * (u + t)) < (2 * L^4) * (2 * L^4) := Nat.mul_lt_mul'' hu1 hu_hi
        linarith
      have hRHS : L^4 * L^4 ≤ g^2 * (v * (v + t)) := by
        have hv2 : L^4 ≤ g * (v + t) := le_trans hv_lo (Nat.mul_le_mul_left g (Nat.le_add_right v t))
        have : L^4 * L^4 ≤ (g * v) * (g * (v + t)) := Nat.mul_le_mul hv_lo hv2
        linarith
      linarith
    have h2 : (g^2 * m) * Qu < (g^2 * m) * (4 * Qv) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have hratio_vu : Qv < 4 * Qu := by
    have h1 : g^2 * (m * Qv) < 4 * (g^2 * (m * Qu)) := by
      rw [hprod_u, hprod_v]
      have hLHS : g^2 * (v * (v + t)) < (2 * L^4) * (2 * L^4) := by
        have hv1 : g * v < 2 * L^4 := lt_of_le_of_lt (Nat.mul_le_mul_left g (Nat.le_add_right v t)) hv_hi
        have : (g * v) * (g * (v + t)) < (2 * L^4) * (2 * L^4) := Nat.mul_lt_mul'' hv1 hv_hi
        linarith
      have hRHS : L^4 * L^4 ≤ g^2 * (u * (u + t)) := by
        have hu2 : L^4 ≤ g * (u + t) := le_trans hu_lo (Nat.mul_le_mul_left g (Nat.le_add_right u t))
        have : L^4 * L^4 ≤ (g * u) * (g * (u + t)) := Nat.mul_le_mul hu_lo hu2
        linarith
      linarith
    have h2 : (g^2 * m) * Qv < (g^2 * m) * (4 * Qu) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h2
  -- Prove Lu.card = Lv.card by ruling out (0,1), (0,2), (1,2) and symmetric cases
  have hcard_eq : Lu.card = Lv.card := by
    have h0_imp : ∀ (A B : Finset ℕ) (QA QB : ℕ), QA = ∏ q ∈ A, q → QB = ∏ q ∈ B, q →
        p ^ B.card ≤ QB → QB < 4 * QA → A.card = 0 → B.card = 0 := by
      intro A B QA QB hQA hQB hpow hlt hA0
      have hQA1 : QA = 1 := by rw [hQA, Finset.card_eq_zero.mp hA0, Finset.prod_empty]
      by_contra hB0
      have hB1 : 1 ≤ B.card := Nat.pos_of_ne_zero hB0
      have hp1 : p ≤ QB := le_trans (by simpa using Nat.pow_le_pow_right (by omega) hB1) hpow
      omega
    have h12_absurd : ∀ (w : ℕ), w ∈ band L g t → ∀ (A B : Finset ℕ) (QA QB : ℕ),
        A ⊆ sig t w → QA = ∏ q ∈ A, q → p ^ B.card ≤ QB → QB < 4 * QA →
        A.card = 1 → B.card = 2 → False := by
      intro w hw A B QA QB hAsub hQA hpow hlt hA1 hB2
      have hQA_lt : g * QA < 2 * L^4 := by rw [hQA]; exact hcard1_lt w hw A hAsub hA1
      have hQB_ge : p^2 ≤ QB := by rw [← hB2]; exact hpow
      have h1 : g * p^2 ≤ g * QB := Nat.mul_le_mul_left g hQB_ge
      have h2 : g * QB < g * (4 * QA) := Nat.mul_lt_mul_of_pos_left hlt hg
      linarith
    by_cases hLu0 : Lu.card = 0
    · exact hLu0.trans (h0_imp Lu Lv Qu Qv rfl rfl hQv_pow hratio_vu hLu0).symm
    · by_cases hLv0 : Lv.card = 0
      · exact (h0_imp Lv Lu Qv Qu rfl rfl hQu_pow hratio_uv hLv0).trans hLv0.symm
      · by_cases hLu1 : Lu.card = 1
        · by_cases hLv1 : Lv.card = 1
          · omega
          · exfalso; exact h12_absurd u hu Lu Lv Qu Qv (Finset.filter_subset _ _) rfl hQv_pow hratio_vu hLu1 (by omega)
        · by_cases hLv1 : Lv.card = 1
          · exfalso; exact h12_absurd v hv Lv Lu Qv Qu (Finset.filter_subset _ _) rfl hQu_pow hratio_uv hLv1 (by omega)
          · omega
  -- Hence (sig t u).card = (sig t v).card, so mu(u)*mu(u+t) = mu(v)*mu(v+t) and product = 1!
  have hsig_eq : (sig t u).card = (sig t v).card := by
    rw [← hunion_u, ← hunion_v, Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint hdisj_v, hcard_eq]
  have hpw : ∀ w ∈ band L g t, pairWeight t w = (-1 : ℤ) ^ (sig t w).card := by
    intro w hw
    obtain ⟨_, _, hw1, hw2, hcop⟩ := hbounds w hw
    have hsq : Squarefree (w * (w + t)) := horizontal hw
    have hm_mul : moebius (w * (w + t)) = moebius w * moebius (w + t) :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [pairWeight, ← hm_mul, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    congr 1
    have hnd : (w * (w + t)).primeFactorsList.Nodup :=
      (Nat.squarefree_iff_nodup_primeFactorsList hsq.ne_zero).mp hsq
    change (w * (w + t)).primeFactorsList.length = (w * (w + t)).primeFactors.card
    rw [← List.toFinset_card_of_nodup hnd]
    rfl
  rw [hpw u hu, hpw v hv, hsig_eq, ← mul_pow]
  norm_num

/-- Corollary: every large first-distinguishing-prime slice is unconditionally nonnegative (≥ 0). -/
theorem large_sliceR_nonneg {L g t p : ℕ} (hg : 0 < g) (A : Finset ℕ)
    (ha : A ⊆ band L g t) (hbig : 8 * L^4 ≤ g * p^2) :
    0 ≤ sliceR A t p := by
  unfold sliceR
  apply Finset.sum_nonneg
  intro u hu
  apply Finset.sum_nonneg
  intro v hv
  have hvA : v ∈ A := Finset.mem_of_mem_erase (mem_filter.mp hv).1
  have hne : u ≠ v := (Finset.ne_of_mem_erase (mem_filter.mp hv).1).symm
  have hp : firstDiff t u v = p := (mem_filter.mp hv).2
  rw [large_firstDiff_positive hg (ha hu) (ha hvA) hne (hp.symm ▸ hbig)]
  norm_num

end
end FirstDiff46
