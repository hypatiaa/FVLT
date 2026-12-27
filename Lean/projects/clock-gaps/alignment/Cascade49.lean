import Occ48

open Rect43 Finset Shift44 Cube45 FirstDiff46 Regime47 Occ48 ArithmeticFunction
open scoped Classical

namespace Cascade49

noncomputable section

/-- Helper: a squarefree number w with 1 < w < 8*L^4 whose prime factors all satisfy 8*L^4 ≤ q^2
    has EXACTLY 1 prime factor. -/
lemma card_primeFactors_eq_one_of_tail {L w : ℕ} (hsq : Squarefree w)
    (h1 : 1 < w) (hlt : w < 8 * L^4)
    (htail : ∀ q ∈ w.primeFactors, 8 * L^4 ≤ q^2) :
    w.primeFactors.card = 1 := by
  have hpos : 0 < w.primeFactors.card := by
    rw [Finset.card_pos]
    obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : w ≠ 1)
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, by omega⟩⟩
  have hle1 : w.primeFactors.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ w.primeFactors.card := hgt
    obtain ⟨q1, hq1, q2, hq2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < w.primeFactors.card)
    have hq1_le : 8 * L^4 ≤ q1^2 := htail q1 hq1
    have hq2_le : 8 * L^4 ≤ q2^2 := htail q2 hq2
    have hsub : ({q1, q2} : Finset ℕ) ⊆ w.primeFactors := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hprod_le : q1 * q2 ≤ w := by
      have h1x : ∏ q ∈ ({q1, q2} : Finset ℕ), q = q1 * q2 := Finset.prod_pair hne
      rw [← h1x]
      calc ∏ q ∈ ({q1, q2} : Finset ℕ), q
          ≤ ∏ q ∈ w.primeFactors, q :=
            Finset.prod_le_prod_of_subset_of_one_le hsub (fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_le)
        _ = w := Nat.prod_primeFactors_of_squarefree hsq
    have hsq_le : (8 * L^4)^2 ≤ (q1 * q2)^2 := by
      rw [sq (8 * L^4), mul_pow]; exact Nat.mul_le_mul hq1_le hq2_le
    have hlt_sq : (q1 * q2)^2 < (8 * L^4)^2 := Nat.pow_lt_pow_left (lt_of_le_of_lt hprod_le hlt) (by decide)
    omega
  omega

/-- Helper: pairWeight t w = (-1)^(sig t w).card on band L 1 t. -/
lemma pairWeight_eq_neg_one_pow {L t w : ℕ} (hw : w ∈ band L 1 t) :
    pairWeight t w = (-1 : ℤ) ^ (sig t w).card := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
  have he := (mem_filter.mp hx).2.2.2.2
  have hsq : Squarefree (x / 1 * (x / 1 + t)) := horizontal hw
  have hmul : moebius (x / 1 * (x / 1 + t)) = moebius (x / 1) * moebius (x / 1 + t) :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime he.2.2.2.2
  rw [pairWeight, ← hmul, ArithmeticFunction.moebius_apply_of_squarefree hsq]
  congr 1
  have hnd : (x / 1 * (x / 1 + t)).primeFactorsList.Nodup :=
    (Nat.squarefree_iff_nodup_primeFactorsList hsq.ne_zero).mp hsq
  change (x / 1 * (x / 1 + t)).primeFactorsList.length = (x / 1 * (x / 1 + t)).primeFactors.card
  rw [← List.toFinset_card_of_nodup hnd]; rfl

/-- Unconditional rigidity for B = ∅, k_M = 0: every such start has pairWeight = +1 (hence m0 = +a). -/
theorem empty_kM0_sign_pos {L t u : ℕ} (hL : 2 ≤ L) (P : Finset ℕ)
    (hu : u ∈ band L 1 t) (hPu : sig t u ⊆ P)
    (hS0 : occCount (P.filter (· ≤ L)) t u = 0)
    (hM0 : occCount (P.filter (fun p => L < p ∧ 1 * p^2 < 8 * L^4)) t u = 0) :
    pairWeight t u = 1 := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  have hm := mem_filter.mp hx
  have hIco := mem_Ico.mp hm.1
  have hlt2 : x + 1 * t < 2 * L^4 := hm.2.2.1
  have he := hm.2.2.2.2
  simp only [Nat.div_one] at hPu hS0 hM0 he ⊢
  have hL4 : 1 < L^4 := by
    have : 2^4 ≤ L^4 := Nat.pow_le_pow_left hL 4
    omega
  have hall_tail : ∀ q ∈ sig t x, 8 * L^4 ≤ q^2 := by
    intro q hq
    have hqP := hPu hq
    by_contra hlt
    by_cases hle : q ≤ L
    · have : q ∈ sig t x ∩ P.filter (· ≤ L) := mem_inter.mpr ⟨hq, mem_filter.mpr ⟨hqP, hle⟩⟩
      rw [Finset.card_eq_zero.mp hS0] at this; exact Finset.notMem_empty q this
    · have : q ∈ sig t x ∩ P.filter (fun p => L < p ∧ 1 * p^2 < 8 * L^4) :=
        mem_inter.mpr ⟨hq, mem_filter.mpr ⟨hqP, by omega, by omega⟩⟩
      rw [Finset.card_eq_zero.mp hM0] at this; exact Finset.notMem_empty q this
  have hsub1 : x.primeFactors ⊆ sig t x := Nat.primeFactors_mono (dvd_mul_right x (x + t)) (Nat.mul_ne_zero (by omega) (by omega))
  have hsub2 : (x + t).primeFactors ⊆ sig t x := Nat.primeFactors_mono (dvd_mul_left (x + t) x) (Nat.mul_ne_zero (by omega) (by omega))
  have hc1 : x.primeFactors.card = 1 :=
    card_primeFactors_eq_one_of_tail he.1 (by omega) (by omega) (fun q hq => hall_tail q (hsub1 hq))
  have hc2 : (x + t).primeFactors.card = 1 :=
    card_primeFactors_eq_one_of_tail he.2.1 (by omega) (by omega) (fun q hq => hall_tail q (hsub2 hq))
  have hdisj : Disjoint x.primeFactors (x + t).primeFactors :=
    Nat.Coprime.disjoint_primeFactors he.2.2.2.2
  have hsig_card : (sig t x).card = 2 := by
    unfold sig
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint hdisj, hc1, hc2]
  have hxband : x ∈ band L 1 t := mem_image.mpr ⟨x, hx, Nat.div_one x⟩
  rw [pairWeight_eq_neg_one_pow hxband, hsig_card]
  norm_num

/-- Unconditional rigidity for B = ∅, k_M = 1: every such start has pairWeight = -1 (hence m1 = -b). -/
theorem empty_kM1_sign_neg {L t u : ℕ} (hL : 2 ≤ L) (P : Finset ℕ)
    (hu : u ∈ band L 1 t) (hPu : sig t u ⊆ P)
    (hS0 : occCount (P.filter (· ≤ L)) t u = 0)
    (hM1 : occCount (P.filter (fun p => L < p ∧ 1 * p^2 < 8 * L^4)) t u = 1) :
    pairWeight t u = -1 := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  have hm := mem_filter.mp hx
  have hIco := mem_Ico.mp hm.1
  have hlt2 : x + 1 * t < 2 * L^4 := hm.2.2.1
  have he := hm.2.2.2.2
  simp only [Nat.div_one] at hPu hS0 hM1 he ⊢
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hM1
  have hp_mem : p ∈ sig t x ∩ P.filter (fun q => L < q ∧ 1 * q^2 < 8 * L^4) := by
    rw [hp_eq]; exact Finset.mem_singleton_self p
  have hp_sig : p ∈ sig t x := (mem_inter.mp hp_mem).1
  have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_sig
  have hp_dvd : p ∣ x * (x + t) := Nat.dvd_of_mem_primeFactors hp_sig
  have hp_gtL : L < p := (mem_filter.mp (mem_inter.mp hp_mem).2).2.1
  have hp_lt : p^2 < 8 * L^4 := by have := (mem_filter.mp (mem_inter.mp hp_mem).2).2.2; omega
  have hother_tail : ∀ q ∈ sig t x, q ≠ p → 8 * L^4 ≤ q^2 := by
    intro q hq hne
    have hqP := hPu hq
    by_contra hlt
    by_cases hle : q ≤ L
    · have : q ∈ sig t x ∩ P.filter (· ≤ L) := mem_inter.mpr ⟨hq, mem_filter.mpr ⟨hqP, hle⟩⟩
      rw [Finset.card_eq_zero.mp hS0] at this; exact Finset.notMem_empty q this
    · have hmem : q ∈ sig t x ∩ P.filter (fun r => L < r ∧ 1 * r^2 < 8 * L^4) :=
        mem_inter.mpr ⟨hq, mem_filter.mpr ⟨hqP, by omega, by omega⟩⟩
      rw [hp_eq] at hmem; exact hne (Finset.mem_singleton.mp hmem)
  have hp_lt_L4 : p < L^4 := by
    have hL4_8 : 8 ≤ L^4 := by
      have : 2^4 ≤ L^4 := Nat.pow_le_pow_left hL 4
      omega
    have hsq : p^2 < (L^4)^2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  have hsub1 : x.primeFactors ⊆ sig t x := Nat.primeFactors_mono (dvd_mul_right x (x + t)) (Nat.mul_ne_zero (by omega) (by omega))
  have hsub2 : (x + t).primeFactors ⊆ sig t x := Nat.primeFactors_mono (dvd_mul_left (x + t) x) (Nat.mul_ne_zero (by omega) (by omega))
  have hsplit_card : ∀ w : ℕ, Squarefree w → L^4 ≤ w → w < 2 * L^4 → w.primeFactors ⊆ sig t x →
      p ∣ w → w.primeFactors.card = 2 := by
    intro w hw_sq hw_lo hw_hi hw_sub hpw
    obtain ⟨c, rfl⟩ := hpw
    have hc_gt1 : 1 < c := by nlinarith
    have hc_lt : c < 8 * L^4 := by nlinarith
    have hc_sq : Squarefree c := hw_sq.squarefree_of_dvd (dvd_mul_left c p)
    have hpc_cop : p.Coprime c := by
      rw [hp_pr.coprime_iff_not_dvd]
      intro hpc
      have hsq2 : p * p ∣ p * c := Nat.mul_dvd_mul_left p hpc
      exact hp_pr.not_isUnit (hw_sq p hsq2)
    have hc_tail : ∀ q ∈ c.primeFactors, 8 * L^4 ≤ q^2 := by
      intro q hq
      have hq_w : q ∈ (p * c).primeFactors := Nat.primeFactors_mono (dvd_mul_left c p) (by omega) hq
      have hq_ne : q ≠ p := by
        rintro rfl
        exact (hp_pr.coprime_iff_not_dvd.mp hpc_cop) (Nat.dvd_of_mem_primeFactors hq)
      exact hother_tail q (hw_sub hq_w) hq_ne
    have hcc : c.primeFactors.card = 1 := card_primeFactors_eq_one_of_tail hc_sq hc_gt1 hc_lt hc_tail
    rw [Nat.primeFactors_mul hp_pr.ne_zero (by omega),
        Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hpc_cop),
        hp_pr.primeFactors, Finset.card_singleton, hcc]
  have hdisj : Disjoint x.primeFactors (x + t).primeFactors :=
    Nat.Coprime.disjoint_primeFactors he.2.2.2.2
  have hsig_card : (sig t x).card = 3 := by
    unfold sig
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint hdisj]
    rcases hp_pr.dvd_mul.mp hp_dvd with hpx | hpxt
    · have hc1 := hsplit_card x he.1 hIco.1 (by omega) hsub1 hpx
      have hnot2 : ¬ p ∣ (x + t) := fun h => hp_pr.ne_one (Nat.eq_one_of_dvd_one (he.2.2.2.2 ▸ Nat.dvd_gcd hpx h))
      have hc2 := card_primeFactors_eq_one_of_tail he.2.1 (by omega) (by omega)
        (fun q hq => hother_tail q (hsub2 hq) (fun heq => hnot2 (heq ▸ Nat.dvd_of_mem_primeFactors hq)))
      omega
    · have hc2 := hsplit_card (x + t) he.2.1 (by omega) (by omega) hsub2 hpxt
      have hnot1 : ¬ p ∣ x := fun h => hp_pr.ne_one (Nat.eq_one_of_dvd_one (he.2.2.2.2 ▸ Nat.dvd_gcd h hpxt))
      have hc1 := card_primeFactors_eq_one_of_tail he.1 (by omega) (by omega)
        (fun q hq => hother_tail q (hsub1 hq) (fun heq => hnot1 (heq ▸ Nat.dvd_of_mem_primeFactors hq)))
      omega
  have hxband : x ∈ band L 1 t := mem_image.mpr ⟨x, hx, Nat.div_one x⟩
  rw [pairWeight_eq_neg_one_pow hxband, hsig_card]
  norm_num

/-- Exact overshoot identity and threshold characterization: (a - b)^2 - a^2 = b*(b - 2a). -/
theorem overshoot_identity (a b : ℤ) :
    (a - b)^2 - a^2 = b * (b - 2 * a) := by
  ring

theorem overshoot_iff_gt_two_a {a b : ℤ} (hb : 0 < b) :
    0 < b * (b - 2 * a) ↔ 2 * a < b := by
  constructor <;> intro h <;> nlinarith

theorem overshoot_of_a_zero (b : ℤ) :
    (0 - b)^2 - (0 : ℤ)^2 = b^2 := by
  ring

/-- Tail-parity flip in B = ∅, k_M = 2: k_T = 2 gives +1, while k_T = 1 gives -1. -/
theorem tail_parity_kM2_flip {L t u : ℕ} (P : Finset ℕ)
    (hu : u ∈ band L 1 t) (hPu : sig t u ⊆ P) (hgl : 1 * L^2 < 8 * L^4)
    (hS0 : occCount (P.filter (· ≤ L)) t u = 0)
    (hM2 : occCount (P.filter (fun p => L < p ∧ 1 * p^2 < 8 * L^4)) t u = 2) :
    (occCount (P.filter (fun p => 8 * L^4 ≤ 1 * p^2)) t u = 2 → pairWeight t u = 1) ∧
    (occCount (P.filter (fun p => 8 * L^4 ≤ 1 * p^2)) t u = 1 → pairWeight t u = -1) := by
  set QS := P.filter (· ≤ L)
  set QM := P.filter (fun p => L < p ∧ 1 * p^2 < 8 * L^4)
  set QT := P.filter (fun p => 8 * L^4 ≤ 1 * p^2)
  have hd1 : Disjoint (sig t u ∩ QS) (sig t u ∩ QM) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_inter, QS, QM, mem_filter] at h1 h2; omega
  have hd2 : Disjoint ((sig t u ∩ QS) ∪ (sig t u ∩ QM)) (sig t u ∩ QT) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_union, mem_inter, QS, QM, QT, mem_filter] at h1 h2
    rcases h1 with ⟨_, _, hle⟩ | ⟨_, _, _, hlt⟩
    · have : 1 * p^2 ≤ 1 * L^2 := Nat.mul_le_mul_left 1 (Nat.pow_le_pow_left hle 2); omega
    · omega
  have hun : (sig t u ∩ QS) ∪ (sig t u ∩ QM) ∪ (sig t u ∩ QT) = sig t u := by
    ext p; simp only [mem_union, mem_inter, QS, QM, QT, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      have hpP := hPu h
      by_cases hle : p ≤ L
      · exact Or.inl (Or.inl ⟨h, hpP, hle⟩)
      · by_cases hlt : 1 * p^2 < 8 * L^4
        · exact Or.inl (Or.inr ⟨h, hpP, by omega, hlt⟩)
        · exact Or.inr ⟨h, hpP, by omega⟩
  have hcard : (sig t u).card = occCount QS t u + occCount QM t u + occCount QT t u := by
    unfold occCount
    calc (sig t u).card = ((sig t u ∩ QS) ∪ (sig t u ∩ QM) ∪ (sig t u ∩ QT)).card := congrArg Finset.card hun.symm
      _ = (sig t u ∩ QS).card + (sig t u ∩ QM).card + (sig t u ∩ QT).card := by
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  constructor <;> intro hT <;> rw [pairWeight_eq_neg_one_pow hu, hcard, hS0, hM2, hT] <;> norm_num

end
end Cascade49
