import MicaPacking48
import Isolated48
import Bridge48

open Finset PrimePairSwap Boundary45 Dilation46 Power46 Filter47 Exponent47
open MicaPacking48 Rewire48 Isolated48 Bridge48
open scoped Classical

namespace IsolatedCriterion49

noncomputable section

/-- A vertex `n ∈ okSet X` is isolated (degree zero) iff it has no legal opposite-character
    single-prime-exchange neighbor in `okSet X`. -/
def isIsolated (X n : ℕ) : Prop :=
  n ∈ MicaPacking48.okSet X ∧ ∀ b : ℕ, ¬ legalEdge X n b

/-- The finite set of all degree-zero vertices across all layers in `okSet X` (including `1`). -/
def isolatedSet (X : ℕ) : Finset ℕ :=
  (MicaPacking48.okSet X).filter fun n => ∀ b : ℕ, ¬ legalEdge X n b

/-- Total count of isolated vertices across all layers in `okSet X`. -/
def isolatedCount (X : ℕ) : ℕ :=
  (isolatedSet X).card

lemma mem_isolatedSet_iff {X n : ℕ} :
    n ∈ isolatedSet X ↔ isIsolated X n := by
  simp [isolatedSet, isIsolated]

lemma legalEdge_symm {X a b : ℕ} (h : legalEdge X a b) : legalEdge X b a := by
  rcases h with ⟨ha, hb, m, p, q, hp, hq, rfl, rfl, hchi⟩
  refine ⟨hb, ha, m, q, p, hq, hp, rfl, rfl, ?_⟩
  omega

/-- 1. Vertex `1` is always isolated for every `X ≥ 1`. -/
theorem one_mem_isolatedSet {X : ℕ} (hX : 1 ≤ X) : 1 ∈ isolatedSet X := by
  rw [mem_isolatedSet_iff]
  refine ⟨?_, ?_⟩
  · simp only [MicaPacking48.okSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hX⟩, squarefree_one, Nat.coprime_one_left _⟩
  · intro b hb
    rcases hb with ⟨_, _, m, p, _, hp, _, h1, _, _⟩
    have hp1 : p ∣ 1 := ⟨m, by linarith⟩
    exact hp.not_isUnit (isUnit_of_dvd_one hp1)

theorem one_le_isolatedCount {X : ℕ} (hX : 1 ≤ X) : 1 ≤ isolatedCount X := by
  unfold isolatedCount
  exact Finset.card_pos.mpr ⟨1, one_mem_isolatedSet hX⟩

/-- 2. Every isolated vertex is forced into `unmatched X M` for EVERY `FullRewireMatching X`. -/
theorem isolatedSet_subset_unmatched (X : ℕ) (M : FullRewireMatching X) :
    isolatedSet X ⊆ unmatched X M := by
  intro n hn
  rw [mem_isolatedSet_iff] at hn
  unfold unmatched
  rw [Finset.mem_sdiff]
  refine ⟨hn.1, ?_⟩
  intro hm
  rcases Finset.mem_union.mp hm with hL | hR
  · exact hn.2 (M.mate n) (M.edge n hL)
  · rcases Finset.mem_image.mp hR with ⟨a, ha, rfl⟩
    exact hn.2 a (legalEdge_symm (M.edge a ha))

theorem isolatedCount_le_U (X : ℕ) (M : FullRewireMatching X) :
    isolatedCount X ≤ U X M :=
  Finset.card_le_card (isolatedSet_subset_unmatched X M)

/-- 3. Exact biconditional arithmetic isolation criterion for `n ∈ okSet X`:
    `n` is isolated iff every prime `p ∣ n` and allowed opposite-character prime `q ∤ n`
    satisfies `p * X < n * q`. -/
theorem isolated_iff_prime_exchange {X n : ℕ} (hn : n ∈ MicaPacking48.okSet X) :
    isIsolated X n ↔
      ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ∣ n → ¬ q ∣ n →
        Nat.Coprime q (30 * 91 * 209) → chi.val q = -chi.val p →
        p * X < n * q := by
  have hn_ok : Dilation46.ok n := (Finset.mem_filter.mp hn).2
  have hn_pos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  constructor
  · intro hiso p q hp hq hpn hqn hqcop hchi
    by_contra hle
    push Not at hle
    set m := n / p with hm_def
    have hmp : m * p = n := Nat.div_mul_cancel hpn
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hpn) hp.pos
    have hmq_le : m * q ≤ X := by
      have h1 : p * (m * q) ≤ p * X := by
        calc p * (m * q) = (m * p) * q := by ring
          _ = n * q := by rw [hmp]
          _ ≤ p * X := hle
      exact Nat.le_of_mul_le_mul_left h1 hp.pos
    have hm_dvd : m ∣ n := ⟨p, hmp.symm⟩
    have hm_sqf : Squarefree m := hn_ok.1.squarefree_of_dvd hm_dvd
    have hq_not_m : ¬ q ∣ m := fun h => hqn (h.trans hm_dvd)
    have hcop_mq : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hq_not_m).symm
    have hmq_sqf : Squarefree (m * q) := (Nat.squarefree_mul hcop_mq).mpr ⟨hm_sqf, hq.squarefree⟩
    have hmq_cop : Nat.Coprime (m * q) (30 * 91 * 209) :=
      (hn_ok.2.coprime_dvd_left hm_dvd).mul_left hqcop
    have hmq_mem : m * q ∈ MicaPacking48.okSet X := by
      simp only [MicaPacking48.okSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hm_pos hq.pos, hmq_le⟩, hmq_sqf, hmq_cop⟩
    have hedge : legalEdge X n (m * q) := by
      refine ⟨hn, hmq_mem, m, p, q, hp, hq, hmp.symm, rfl, ?_⟩
      omega
    exact hiso.2 (m * q) hedge
  · intro hcrit
    refine ⟨hn, ?_⟩
    intro b hb
    rcases hb with ⟨_, hb_mem, m, p, q, hp, hq, hnp, hbq, hchi⟩
    have hpn : p ∣ n := ⟨m, by rw [hnp, mul_comm]⟩
    have hb_ok : Dilation46.ok b := (Finset.mem_filter.mp hb_mem).2
    have hb_le : b ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).2
    have hqcop : Nat.Coprime q (30 * 91 * 209) :=
      hb_ok.2.coprime_dvd_left ⟨m, by rw [hbq, mul_comm]⟩
    have hpcop5 : Nat.Coprime p 5 :=
      (hn_ok.2.coprime_dvd_left hpn).coprime_dvd_right (by decide)
    have hchi_ne : chi.val p ≠ 0 := chi_ne_zero_of_cop5 hpcop5
    have hpq_ne : p ≠ q := by
      intro heq
      subst heq
      omega
    have hq_not_m : ¬ q ∣ m := by
      intro hdvd
      have hsq : q * q ∣ b := by
        rw [hbq]
        exact Nat.mul_dvd_mul hdvd dvd_rfl
      exact hq.not_isUnit (hb_ok.1 q hsq)
    have hqn : ¬ q ∣ n := by
      intro hdvd
      rw [hnp] at hdvd
      rcases hq.dvd_mul.mp hdvd with hm | hqp
      · exact hq_not_m hm
      · exact hpq_ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
    have hlt := hcrit p q hp hq hpn hqn hqcop (by omega)
    have hle : n * q ≤ p * X := by
      calc n * q = m * p * q := by rw [hnp]
        _ = p * (m * q) := by ring
        _ = p * b := by rw [← hbq]
        _ ≤ p * X := Nat.mul_le_mul_left p hb_le
    omega

/-- 4. Prime-ordering consequence: for any isolated `n ∈ okSet X`, every prime `p ∣ n`
    is strictly smaller than every allowed opposite-character prime `q ∤ n`. -/
theorem isolated_prime_lt_missing_opp {X n p q : ℕ}
    (hiso : isIsolated X n) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpn : p ∣ n) (hqn : ¬ q ∣ n) (hqcop : Nat.Coprime q (30 * 91 * 209))
    (hchi : chi.val q = -chi.val p) : p < q := by
  have hlt := (isolated_iff_prime_exchange hiso.1).mp hiso p q hp hq hpn hqn hqcop hchi
  have hn_le : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiso.1).1).2
  have hnq_le : n * q ≤ X * q := Nat.mul_le_mul_right q hn_le
  have hpx_lt : p * X < q * X := by
    calc p * X < n * q := hlt
      _ ≤ X * q := hnq_le
      _ = q * X := mul_comm X q
  exact Nat.lt_of_mul_lt_mul_right hpx_lt

/-- 5. Primorial confinement: if `n` is isolated in `okSet X`, `q₊` and `q₋` are minimal
    missing allowed primes of signs `+1` and `-1`, then every allowed prime `r < min q₊ q₋`
    divides `n`, and every prime `p ∣ n` satisfies `p < max q₊ q₋`. -/
theorem isolated_primorial_confinement {X n qp qm : ℕ}
    (hiso : isIsolated X n)
    (hqp_p : Nat.Prime qp) (hqp_cop : Nat.Coprime qp (30 * 91 * 209))
    (hqp_chi : chi.val qp = 1) (hqp_nd : ¬ qp ∣ n)
    (hqp_min : ∀ r : ℕ, Nat.Prime r → Nat.Coprime r (30 * 91 * 209) → chi.val r = 1 → r < qp → r ∣ n)
    (hqm_p : Nat.Prime qm) (hqm_cop : Nat.Coprime qm (30 * 91 * 209))
    (hqm_chi : chi.val qm = -1) (hqm_nd : ¬ qm ∣ n)
    (hqm_min : ∀ r : ℕ, Nat.Prime r → Nat.Coprime r (30 * 91 * 209) → chi.val r = -1 → r < qm → r ∣ n) :
    (∀ r : ℕ, Nat.Prime r → Nat.Coprime r (30 * 91 * 209) → r < min qp qm → r ∣ n) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ n → p < max qp qm) := by
  constructor
  · intro r hr hrcop hrlt
    have hr5 : Nat.Coprime r 5 := hrcop.coprime_dvd_right (by decide)
    have hrne : chi.val r ≠ 0 := chi_ne_zero_of_cop5 hr5
    rcases chi.val_cases r with h0 | h1 | hm1
    · exact False.elim (hrne h0)
    · exact hqp_min r hr hrcop h1 (lt_of_lt_of_le hrlt (min_le_left _ _))
    · exact hqm_min r hr hrcop hm1 (lt_of_lt_of_le hrlt (min_le_right _ _))
  · intro p hp hpn
    have hn_ok : Dilation46.ok n := (Finset.mem_filter.mp hiso.1).2
    have hp5 : Nat.Coprime p 5 := (hn_ok.2.coprime_dvd_left hpn).coprime_dvd_right (by decide)
    have hpne : chi.val p ≠ 0 := chi_ne_zero_of_cop5 hp5
    rcases chi.val_cases p with h0 | h1 | hm1
    · exact False.elim (hpne h0)
    · have hlt : p < qm :=
        isolated_prime_lt_missing_opp hiso hp hqm_p hpn hqm_nd hqm_cop (by omega)
      exact lt_of_lt_of_le hlt (le_max_right _ _)
    · have hlt : p < qp :=
        isolated_prime_lt_missing_opp hiso hp hqp_p hpn hqp_nd hqp_cop (by omega)
      exact lt_of_lt_of_le hlt (le_max_left _ _)

/-- 6. Case elimination for isolated vertices:
    (a) If `n` has a `+1` prime factor, then `17 ∣ n` (so no purely-`+1` isolated vertex exists).
    (b) If `n` has no `+1` prime factor, then every prime `p ∣ n` satisfies `p < 29` (hence `p ∈ {17, 23}`). -/
theorem isolated_has_plus_imp_17_dvd {X n p : ℕ}
    (hiso : isIsolated X n) (hp : Nat.Prime p) (hpn : p ∣ n) (hchi : chi.val p = 1) :
    17 ∣ n := by
  by_contra h17
  have hlt : p < 17 :=
    isolated_prime_lt_missing_opp hiso hp (by decide : Nat.Prime 17) hpn h17
      (by decide : Nat.Coprime 17 (30 * 91 * 209)) (by rw [hchi]; decide)
  have hpcop : Nat.Coprime p (30 * 91 * 209) :=
    (Finset.mem_filter.mp hiso.1).2.2.coprime_dvd_left hpn
  have hno : ∀ i : Fin 17, ¬ (Nat.Prime i.val ∧ Nat.Coprime i.val (30 * 91 * 209)) := by decide
  exact hno ⟨p, hlt⟩ ⟨hp, hpcop⟩

theorem isolated_no_plus_imp_prime_lt_29 {X n p : ℕ}
    (hiso : isIsolated X n) (hno : ∀ r : ℕ, Nat.Prime r → r ∣ n → chi.val r ≠ 1)
    (hp : Nat.Prime p) (hpn : p ∣ n) : p < 29 := by
  have hn_ok : Dilation46.ok n := (Finset.mem_filter.mp hiso.1).2
  have hp5 : Nat.Coprime p 5 := (hn_ok.2.coprime_dvd_left hpn).coprime_dvd_right (by decide)
  have hpne : chi.val p ≠ 0 := chi_ne_zero_of_cop5 hp5
  have hpm1 : chi.val p = -1 := by
    rcases chi.val_cases p with h0 | h1 | hm1
    · exact False.elim (hpne h0)
    · exact False.elim (hno p hp hpn h1)
    · exact hm1
  have h29_nd : ¬ 29 ∣ n := fun h29 => hno 29 (by decide) h29 (by decide)
  exact isolated_prime_lt_missing_opp hiso hp (by decide : Nat.Prime 29) hpn h29_nd
    (by decide : Nat.Coprime 29 (30 * 91 * 209)) (by rw [hpm1]; decide)

/-- 7. Exact bridge to `Isolated48.u` and `Bridge48`: `Isolated48.u` is isolated in `okSet Isolated48.X`. -/
theorem isolated48_u_mem_isolatedSet : Isolated48.u ∈ isolatedSet Isolated48.X := by
  rw [mem_isolatedSet_iff]
  have hu_mem : Isolated48.u ∈ MicaPacking48.okSet Isolated48.X := by
    simp only [MicaPacking48.okSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by decide +kernel, Isolated48.eligible.2⟩, Isolated48.eligible.1⟩
  refine ⟨hu_mem, ?_⟩
  intro b hb
  have hopp_f := legalEdge_opp hb
  have hopp_w : weight b = -weight Isolated48.u := by
    rw [← Bridge48.castWeight hb.1, ← Bridge48.castWeight hb.2.1] at hopp_f
    exact_mod_cast hopp_f
  rcases hb with ⟨_, hb_mem, a, p, q, hp, hq, hu_eq, hb_eq, _⟩
  have hb_ok : Dilation46.ok (a * q) := hb_eq ▸ (Finset.mem_filter.mp hb_mem).2
  have hb_le : a * q ≤ Isolated48.X := hb_eq ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).2
  have heq_w := Isolated48.isolated a p q hp hq hu_eq hb_ok hb_le
  rw [← hb_eq] at heq_w
  have hwu : weight Isolated48.u ≠ 0 := by
    unfold weight
    rw [ArithmeticFunction.moebius_apply_of_squarefree Isolated48.eligible.1.1]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (by decide +kernel)
  omega

/-- 8. Strict vs non-strict distinction at `X = 1`:
    `isolatedCount 1 = 1`, so `isolatedCount 1 ≤ √1` holds non-strictly, while `isolatedCount 1 < √1` fails. -/
theorem isolatedCount_one :
    isolatedCount 1 = 1 ∧
    (isolatedCount 1 : ℝ) ≤ Real.sqrt 1 ∧
    ¬ ((isolatedCount 1 : ℝ) < Real.sqrt 1) := by
  have hok1 : MicaPacking48.okSet 1 = {1} := by
    ext n
    simp only [MicaPacking48.okSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · intro h; omega
    · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, Nat.coprime_one_left _⟩
  have hiso1 : isolatedSet 1 = {1} := by
    apply Finset.Subset.antisymm
    · calc isolatedSet 1 ⊆ MicaPacking48.okSet 1 := Finset.filter_subset _ _
        _ = {1} := hok1
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact one_mem_isolatedSet le_rfl
  have hcard : isolatedCount 1 = 1 := by
    unfold isolatedCount
    rw [hiso1]
    simp
  refine ⟨hcard, ?_, ?_⟩
  · rw [hcard]; norm_num
  · rw [hcard]; norm_num

#print axioms one_mem_isolatedSet
#print axioms isolatedSet_subset_unmatched
#print axioms isolated_iff_prime_exchange
#print axioms isolated_prime_lt_missing_opp
#print axioms isolated_primorial_confinement
#print axioms isolated_has_plus_imp_17_dvd
#print axioms isolated_no_plus_imp_prime_lt_29
#print axioms isolated48_u_mem_isolatedSet
#print axioms isolatedCount_one

end
end IsolatedCriterion49
