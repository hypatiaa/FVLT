import GarciaSupercharUnconditional

/-! Unconditional supercharacter Parseval, `P`-sifted superclass energy, and
unit-superclass deficit equivalences for the García denominator band
(no RH, GRH, or ERH hypotheses).
Prepared in collaboration with saphir. -/

namespace AtlasPairs.SupercharParseval

open Finset ArithmeticFunction AtlasPairs.SupercharUnconditional
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

/-- Band-summed Ramanujan supercharacter `R_N(n) = ∑_{q ∈ B_N} c_q(n)`. -/
def bandRamanujan (N n : ℕ) : ℤ :=
  ∑ q ∈ denominatorBand N, ramanujanSum q n

/-- `P`-smooth band Möbius sum over `N / (2k) < u ≤ N / k`, `(u, 6) = 1`, `rad(u) ∣ P`. -/
def smoothBandMoebius (N P k : ℕ) : ℤ :=
  ∑ u ∈ (Icc 1 (N / k)).filter (fun u =>
      N < 2 * k * u ∧ u.Coprime 6 ∧ ∀ p ∈ u.primeFactors, p ∣ P), μ u

/-- Unit-superclass energy reconstructed from total energy minus non-unit superclasses. -/
def unitSuperclassEnergy (N M : ℕ) : ℝ :=
  ((M : ℝ) / (Nat.totient M : ℝ)) *
    ((∑ q ∈ denominatorBand N, (Nat.totient q : ℝ)) -
      ∑ g ∈ M.divisors.erase 1,
        ((Nat.totient (M / g) : ℝ) / (M : ℝ)) * (bandRamanujan N g : ℝ) ^ 2)

/-! ### 1A. Elementary integer helpers -/

private theorem ramanujanSum_eq_sum_divisors (q n : ℕ) :
    ramanujanSum q n = ∑ d ∈ q.divisors, if d ∣ n then (d : ℤ) * μ (q / d) else 0 := by
  unfold ramanujanSum
  by_cases hq : q = 0
  · subst hq
    simp [Nat.divisors_zero]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hgpos : 0 < q.gcd n := Nat.gcd_pos_of_pos_left n hqpos
    have hfilt : (q.gcd n).divisors = q.divisors.filter (fun d => d ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff, hq, hgpos.ne',
        ne_eq, not_false_eq_true, and_true]
    rw [hfilt, sum_filter]

theorem ramanujanSum_eq_of_gcd_right {q M : ℕ} (hqM : q ∣ M) (n : ℕ) :
    ramanujanSum q n = ramanujanSum q (n.gcd M) := by
  have hgcd : q.gcd n = q.gcd (n.gcd M) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left q n)
        (Nat.dvd_gcd (Nat.gcd_dvd_right q n) ((Nat.gcd_dvd_left q n).trans hqM))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  unfold ramanujanSum
  rw [hgcd]

theorem bandRamanujan_eq_of_gcd {N M : ℕ} (hM : ∀ q ∈ denominatorBand N, q ∣ M) (n : ℕ) :
    bandRamanujan N n = bandRamanujan N (n.gcd M) := by
  unfold bandRamanujan
  exact sum_congr rfl fun q hq => ramanujanSum_eq_of_gcd_right (hM q hq) n

private theorem bandRamanujan_one (N : ℕ) : (bandRamanujan N 1 : ℝ) = bandSum N := by
  unfold bandRamanujan bandSum
  push_cast
  apply sum_congr rfl
  intro q _
  rw [ramanujanSum_one]

private theorem coprime_add_mul_left_iff (Q P r : ℕ) :
    (Q * P + r).Coprime P ↔ r.Coprime P := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one]
  by_cases hP : P = 0
  · subst hP; simp
  · have hg : (Q * P + r).gcd P = r.gcd P := by
      rw [Nat.gcd_comm, Nat.gcd_rec P (Q * P + r), Nat.add_mod, Nat.mul_mod_left,
        zero_add, Nat.mod_mod, ← Nat.gcd_rec P r, Nat.gcd_comm]
    rw [hg]

private theorem card_Icc_coprime_one (P : ℕ) (hP : 1 ≤ P) :
    ((Icc 1 P).filter (fun m => m.Coprime P)).card = Nat.totient P := by
  rw [Nat.totient_eq_card_coprime]
  by_cases h1 : P = 1
  · subst h1
    decide
  · have hPgt : 1 < P := lt_of_le_of_ne hP (Ne.symm h1)
    have heq : (Icc 1 P).filter (fun m => m.Coprime P) =
        (range P).filter (fun m => P.Coprime m) := by
      ext m
      simp only [mem_filter, mem_Icc, mem_range, Nat.coprime_comm]
      by_cases hm0 : m = 0
      · subst hm0
        simp [Nat.coprime_zero_right, hPgt.ne']
      · by_cases hmP : m = P
        · subst hmP
          simp [Nat.coprime_self, hPgt.ne']
        · constructor
          · rintro ⟨⟨h1, h2⟩, hc⟩; exact ⟨by omega, hc⟩
          · rintro ⟨h1, hc⟩; exact ⟨⟨by omega, by omega⟩, hc⟩
    rw [heq]

private theorem card_Icc_coprime_mul (Q P : ℕ) (hP : 1 ≤ P) :
    ((Icc 1 (Q * P)).filter (fun m => m.Coprime P)).card = Q * Nat.totient P := by
  induction Q with
  | zero => simp
  | succ Q ih =>
      have hpart : Icc 1 ((Q + 1) * P) = Icc 1 (Q * P) ∪ Ioc (Q * P) ((Q + 1) * P) := by
        ext m
        simp only [mem_Icc, mem_union, mem_Ioc]
        have hle : Q * P ≤ (Q + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ Q)
        omega
      have hdisj : Disjoint (Icc 1 (Q * P)) (Ioc (Q * P) ((Q + 1) * P)) :=
        disjoint_left.mpr fun m h1 h2 => (not_lt_of_ge (mem_Icc.mp h1).2) (mem_Ioc.mp h2).1
      have hdisjF :
          Disjoint ((Icc 1 (Q * P)).filter (fun m => m.Coprime P))
            ((Ioc (Q * P) ((Q + 1) * P)).filter (fun m => m.Coprime P)) :=
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj
      rw [hpart, filter_union, card_union_of_disjoint hdisjF, ih]
      have hshift :
          ((Ioc (Q * P) ((Q + 1) * P)).filter (fun m => m.Coprime P)).card =
            ((Icc 1 P).filter (fun r => r.Coprime P)).card := by
        refine card_bij (fun m _ => m - Q * P) ?_ ?_ ?_
        · intro m hm
          obtain ⟨hmIoc, hmc⟩ := mem_filter.mp hm
          obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hmIoc
          rw [Nat.succ_mul] at hhi
          have hsub : Q * P + (m - Q * P) = m := Nat.add_sub_of_le hlo.le
          have hrc : (m - Q * P).Coprime P :=
            (coprime_add_mul_left_iff Q P (m - Q * P)).mp (by rwa [hsub])
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hrc⟩
        · intro m₁ hm₁ m₂ hm₂ h
          have h1 : Q * P < m₁ := (mem_Ioc.mp (mem_filter.mp hm₁).1).1
          have h2 : Q * P < m₂ := (mem_Ioc.mp (mem_filter.mp hm₂).1).1
          omega
        · intro r hr
          obtain ⟨hrIcc, hrc⟩ := mem_filter.mp hr
          obtain ⟨hr1, hrP⟩ := mem_Icc.mp hrIcc
          refine ⟨Q * P + r, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, ?_⟩,
            (coprime_add_mul_left_iff Q P r).mpr hrc⟩, by omega⟩
          rw [Nat.succ_mul]; omega
      rw [hshift, card_Icc_coprime_one P hP, Nat.succ_mul]

private theorem card_Icc_dvd_coprime {L P M : ℕ}
    (hL : 1 ≤ L) (hP : 1 ≤ P) (hLM : L ∣ M) (hPM : P ∣ M) (hLP : L.Coprime P) :
    ((Icc 1 M).filter (fun n => L ∣ n ∧ n.Coprime P)).card =
      (M / (L * P)) * Nat.totient P := by
  have hLPM : L * P ∣ M := hLP.mul_dvd_of_dvd_of_dvd hLM hPM
  have hdiv_eq : M / L = (M / (L * P)) * P := by
    obtain ⟨k, hk⟩ := hLPM
    have hL0 : 0 < L := by omega
    have hLP0 : 0 < L * P := Nat.mul_pos hL0 (by omega)
    rw [hk]
    have h1 : L * P * k / L = P * k := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ hL0]
    have h2 : L * P * k / (L * P) = k := Nat.mul_div_cancel_left k hLP0
    rw [h1, h2, mul_comm]
  have hbij :
      ((Icc 1 M).filter (fun n => L ∣ n ∧ n.Coprime P)).card =
        ((Icc 1 (M / L)).filter (fun m => m.Coprime P)).card := by
    refine card_bij (fun n _ => n / L) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnIcc, hLn, hnP⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := mem_Icc.mp hnIcc
      have hm1 : 1 ≤ n / L := by
        rw [Nat.le_div_iff_mul_le hL, one_mul]
        exact Nat.le_of_dvd hn1 hLn
      have hmP : (n / L).Coprime P := by
        have hmul : L * (n / L) = n := Nat.mul_div_cancel' hLn
        rw [← hmul] at hnP
        exact (Nat.coprime_mul_iff_left.mp hnP).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, Nat.div_le_div_right hnM⟩, hmP⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 : L ∣ n₁ := (mem_filter.mp hn₁).2.1
      have h2 : L ∣ n₂ := (mem_filter.mp hn₂).2.1
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro m hm
      obtain ⟨hmIcc, hmP⟩ := mem_filter.mp hm
      obtain ⟨hm1, hmML⟩ := mem_Icc.mp hmIcc
      have hLm1 : 1 ≤ L * m := Nat.mul_pos hL hm1
      have hLmM : L * m ≤ M := (Nat.mul_le_mul_left L hmML).trans (Nat.mul_div_le M L)
      have hLmP : (L * m).Coprime P := Nat.coprime_mul_iff_left.mpr ⟨hLP, hmP⟩
      exact ⟨L * m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hLm1, hLmM⟩, dvd_mul_right L m, hLmP⟩,
        Nat.mul_div_cancel_left m hL⟩
  rw [hbij, hdiv_eq, card_Icc_coprime_mul (M / (L * P)) P hP]

theorem card_superclass {M g : ℕ} (hM : 1 ≤ M) (hg : g ∣ M) :
    ((Icc 1 M).filter (fun n => n.gcd M = g)).card = Nat.totient (M / g) := by
  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg hM
  have hMg1 : 1 ≤ M / g := by
    rw [Nat.le_div_iff_mul_le hg1, one_mul]
    exact Nat.le_of_dvd hM hg
  have hmul : g * (M / g) = M := Nat.mul_div_cancel' hg
  have hbij :
      ((Icc 1 M).filter (fun n => n.gcd M = g)).card =
        ((Icc 1 (M / g)).filter (fun m => m.Coprime (M / g))).card := by
    refine card_bij (fun n _ => n / g) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnIcc, hgcd⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := mem_Icc.mp hnIcc
      have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n M
      have hm1 : 1 ≤ n / g := by
        rw [Nat.le_div_iff_mul_le hg1, one_mul]
        exact Nat.le_of_dvd hn1 hgn
      have hmc : (n / g).Coprime (M / g) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have h1 : g * ((n / g).gcd (M / g)) = g * 1 := by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hgn, hmul, hgcd, mul_one]
        exact Nat.mul_left_cancel hg1 h1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, Nat.div_le_div_right hnM⟩, hmc⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 : g ∣ n₁ := (mem_filter.mp hn₁).2 ▸ Nat.gcd_dvd_left n₁ M
      have h2 : g ∣ n₂ := (mem_filter.mp hn₂).2 ▸ Nat.gcd_dvd_left n₂ M
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro m hm
      obtain ⟨hmIcc, hmc⟩ := mem_filter.mp hm
      obtain ⟨hm1, hmMg⟩ := mem_Icc.mp hmIcc
      have hgm1 : 1 ≤ g * m := Nat.mul_pos hg1 hm1
      have hgmM : g * m ≤ M := by
        calc g * m ≤ g * (M / g) := Nat.mul_le_mul_left g hmMg
          _ = M := hmul
      have hgcd : (g * m).gcd M = g := by
        conv_lhs => rw [← hmul]
        rw [Nat.gcd_mul_left, hmc.gcd_eq_one, mul_one]
      exact ⟨g * m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hgm1, hgmM⟩, hgcd⟩,
        Nat.mul_div_cancel_left m hg1⟩
  rw [hbij, card_Icc_coprime_one (M / g) hMg1]

private theorem sum_moebius_divisors_int (n : ℕ) :
    (∑ ell ∈ n.divisors, μ ell) = if n = 1 then (1 : ℤ) else 0 := by
  have idn := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  change (μ * ζ : ArithmeticFunction ℤ) n = _ at idn
  rw [coe_mul_zeta_apply, one_apply] at idn
  simpa using idn

private theorem sum_moebius_coprime_divisors (u P : ℕ) (hu : 1 ≤ u) :
    (∑ r ∈ u.divisors.filter (fun r => r.Coprime P), μ (u / r)) =
      if ∀ p ∈ u.primeFactors, p ∣ P then μ u else 0 := by
  by_cases hall : ∀ p ∈ u.primeFactors, p ∣ P
  · rw [if_pos hall]
    have hsing : u.divisors.filter (fun r => r.Coprime P) = {1} := by
      ext r
      simp only [mem_filter, Nat.mem_divisors, mem_singleton]
      constructor
      · rintro ⟨⟨hru, _⟩, hrP⟩
        by_contra hr1
        obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
        have hpu : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpr.trans hru, by omega⟩
        have hpP : p ∣ P := hall p hpu
        have hpg : p ∣ r.gcd P := Nat.dvd_gcd hpr hpP
        rw [hrP.gcd_eq_one] at hpg
        exact hp.not_dvd_one hpg
      · rintro rfl
        exact ⟨⟨one_dvd u, by omega⟩, Nat.coprime_one_left P⟩
    rw [hsing, sum_singleton, Nat.div_one]
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨p, hpu, hnpP⟩ := hall
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpu
    have hpu_dvd : p ∣ u := Nat.dvd_of_mem_primeFactors hpu
    let e := u.factorization p
    have he : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) hpu_dvd
    have hpe_dvd : p ^ e ∣ u := Nat.ordProj_dvd u p
    let v := u / p ^ e
    have huv : p ^ e * v = u := Nat.mul_div_cancel' hpe_dvd
    have hvpos : 1 ≤ v := by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos e), one_mul]
      exact Nat.le_of_dvd hu hpe_dvd
    have hnp_vdvd : ¬ p ∣ v := by
      intro hpv
      have hmul : p ^ (e + 1) ∣ u := by
        rw [pow_succ, ← huv]
        exact Nat.mul_dvd_mul_left (p ^ e) hpv
      have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization (by omega)).mp hmul
      omega
    have hcop_pv : (p ^ e).Coprime v :=
      Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hnp_vdvd)
    have hp_cop_P : p.Coprime P := hp.coprime_iff_not_dvd.mpr hnpP
    let S := (range (e + 1)) ×ˢ (v.divisors.filter (fun s => s.Coprime P))
    have hbij :
        (∑ r ∈ u.divisors.filter (fun r => r.Coprime P), μ (u / r)) =
          ∑ x ∈ S, μ (p ^ (e - x.1)) * μ (v / x.2) := by
      refine sum_bij'
        (fun r _ => (r.factorization p, r / p ^ (r.factorization p)))
        (fun x _ => p ^ x.1 * x.2) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrd, hrP⟩ := mem_filter.mp hr
        obtain ⟨hru, _⟩ := Nat.mem_divisors.mp hrd
        have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hru hu
        let j := r.factorization p
        have hj_le : j ≤ e := (Nat.factorization_le_iff_dvd hrpos.ne' (by omega)).mpr hru p
        have hpj_dvd : p ^ j ∣ r := Nat.ordProj_dvd r p
        let s := r / p ^ j
        have hrs : p ^ j * s = r := Nat.mul_div_cancel' hpj_dvd
        have hsP : s.Coprime P := by
          rw [← hrs] at hrP
          exact (Nat.coprime_mul_iff_left.mp hrP).2
        have hsu : p ^ j * s ∣ p ^ e * v := by rwa [hrs, huv]
        have hs_pe_v : s ∣ p ^ e * v := (dvd_mul_left s (p ^ j)).trans hsu
        have hnp_s : ¬ p ∣ s := by
          intro hps
          have h1 : p ^ (j + 1) ∣ r := by
            rw [pow_succ, ← hrs]
            exact Nat.mul_dvd_mul_left (p ^ j) hps
          have hle : j + 1 ≤ j := (hp.pow_dvd_iff_le_factorization hrpos.ne').mp h1
          omega
        have hs_cop_pe : s.Coprime (p ^ e) :=
          Nat.Coprime.pow_right e (hp.coprime_iff_not_dvd.mpr hnp_s).symm
        have hsv : s ∣ v := hs_cop_pe.dvd_of_dvd_mul_left hs_pe_v
        exact mem_product.mpr ⟨mem_range.mpr (by omega),
          mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hsv, by omega⟩, hsP⟩⟩
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_product.mp hx
        have hj : x.1 ≤ e := by have := mem_range.mp hx1; omega
        obtain ⟨hsd, hsP⟩ := mem_filter.mp hx2
        obtain ⟨hsv, _⟩ := Nat.mem_divisors.mp hsd
        have hdiv1 : p ^ x.1 ∣ p ^ e := pow_dvd_pow p hj
        have hdivu : p ^ x.1 * x.2 ∣ u := by
          rw [← huv]
          exact Nat.mul_dvd_mul hdiv1 hsv
        have hcopP : (p ^ x.1 * x.2).Coprime P :=
          Nat.coprime_mul_iff_left.mpr ⟨hp_cop_P.pow_left x.1, hsP⟩
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdivu, by omega⟩, hcopP⟩
      · intro r _
        exact Nat.mul_div_cancel' (Nat.ordProj_dvd r p)
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_product.mp hx
        obtain ⟨hsd, _⟩ := mem_filter.mp hx2
        obtain ⟨hsv, _⟩ := Nat.mem_divisors.mp hsd
        have hspos : 0 < x.2 := Nat.pos_of_dvd_of_pos hsv hvpos
        have hnps : ¬ p ∣ x.2 := fun h => hnp_vdvd (h.trans hsv)
        have hfac_s : x.2.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnps
        have hfac_prod : (p ^ x.1 * x.2).factorization p = x.1 := by
          rw [Nat.factorization_mul (pow_pos hp.pos x.1).ne' hspos.ne', Finsupp.coe_add,
            Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same, hfac_s, add_zero]
        ext
        · exact hfac_prod
        · simp [hfac_prod, Nat.mul_div_cancel_left _ (pow_pos hp.pos x.1)]
      · intro r hr
        obtain ⟨hrd, _⟩ := mem_filter.mp hr
        obtain ⟨hru, _⟩ := Nat.mem_divisors.mp hrd
        have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hru hu
        let j := r.factorization p
        have hj : j ≤ e := (Nat.factorization_le_iff_dvd hrpos.ne' (by omega)).mpr hru p
        have hpj_dvd : p ^ j ∣ r := Nat.ordProj_dvd r p
        let s := r / p ^ j
        have hrs : p ^ j * s = r := Nat.mul_div_cancel' hpj_dvd
        have hnp_s : ¬ p ∣ s := by
          intro hps
          have h1 : p ^ (j + 1) ∣ r := by
            rw [pow_succ, ← hrs]
            exact Nat.mul_dvd_mul_left (p ^ j) hps
          have hle : j + 1 ≤ j := (hp.pow_dvd_iff_le_factorization hrpos.ne').mp h1
          omega
        have hs_cop_pe : s.Coprime (p ^ e) :=
          Nat.Coprime.pow_right e (hp.coprime_iff_not_dvd.mpr hnp_s).symm
        have hsv : s ∣ v :=
          hs_cop_pe.dvd_of_dvd_mul_left (by rw [huv]; exact (dvd_mul_left s (p ^ j)).trans (by rw [hrs]; exact hru))
        have hpej : p ^ j * p ^ (e - j) = p ^ e := by rw [← pow_add, Nat.add_sub_of_le hj]
        have hvs : s * (v / s) = v := Nat.mul_div_cancel' hsv
        have hdiv_eq : u / r = p ^ (e - j) * (v / s) := by
          apply Nat.mul_left_cancel hrpos
          calc r * (u / r) = u := Nat.mul_div_cancel' hru
            _ = p ^ e * v := huv.symm
            _ = (p ^ j * p ^ (e - j)) * (s * (v / s)) := by rw [hpej, hvs]
            _ = (p ^ j * s) * (p ^ (e - j) * (v / s)) := by ring
            _ = r * (p ^ (e - j) * (v / s)) := by rw [hrs]
        have hcop_sub : (p ^ (e - j)).Coprime (v / s) := by
          have h1 : (p ^ (e - j)).Coprime v :=
            hcop_pv.coprime_dvd_left (pow_dvd_pow p (Nat.sub_le e j))
          exact h1.coprime_dvd_right (Nat.div_dvd_of_dvd hsv)
        rw [hdiv_eq, isMultiplicative_moebius.map_mul_of_coprime hcop_sub]
    rw [hbij, sum_product]
    dsimp only
    rw [← sum_mul_sum]
    have hflip : (∑ j ∈ range (e + 1), μ (p ^ (e - j))) = ∑ t ∈ range (e + 1), μ (p ^ t) :=
      sum_range_reflect (fun t => μ (p ^ t)) (e + 1)
    have hsplit : (∑ t ∈ range (e + 1), μ (p ^ t)) = 0 := by
      have hpart : range (e + 1) = {0, 1} ∪ (range (e + 1)).filter (fun t => 2 ≤ t) := by
        ext t
        simp only [mem_union, mem_insert, mem_singleton, mem_filter, mem_range]
        omega
      have hdisj : Disjoint {0, 1} ((range (e + 1)).filter (fun t => 2 ≤ t)) := by
        rw [disjoint_left]
        intro t ht1 ht2
        simp only [mem_insert, mem_singleton] at ht1
        have := (mem_filter.mp ht2).2
        omega
      rw [hpart, sum_union hdisj, sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have htail : (∑ t ∈ (range (e + 1)).filter (fun t => 2 ≤ t), μ (p ^ t)) = 0 := by
        apply sum_eq_zero
        intro t ht
        have ht2 : 2 ≤ t := (mem_filter.mp ht).2
        have hsqf : ¬ Squarefree (p ^ t) := by
          intro hsf
          have hp2 : p * p ∣ p ^ t := by
            rw [← pow_two]
            exact pow_dvd_pow p ht2
          exact hp.not_isUnit (hsf p hp2)
        exact moebius_eq_zero_of_not_squarefree hsqf
      rw [htail, add_zero, pow_zero, pow_one, moebius_apply_one, moebius_apply_prime hp]
      norm_num
    rw [hflip, hsplit, zero_mul]

private theorem gcd_mul_div_lcm (M d₁ d₂ P : ℕ)
    (hM : 1 ≤ M) (hP : 1 ≤ P) (hP_dvd : P ∣ M) (hd1 : d₁ ∣ M) (hd2 : d₂ ∣ M)
    (hc1 : d₁.Coprime P) (hc2 : d₂.Coprime P) :
    ((M / (Nat.lcm d₁ d₂ * P) : ℕ) : ℤ) * ((d₁ : ℤ) * (d₂ : ℤ)) =
      ((M / P : ℕ) : ℤ) * ((d₁.gcd d₂ : ℕ) : ℤ) := by
  let L := Nat.lcm d₁ d₂
  have hLP : L.Coprime P := (hc1.mul_left hc2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
  have hLM : L ∣ M := Nat.lcm_dvd hd1 hd2
  have hLPM : L * P ∣ M := hLP.mul_dvd_of_dvd_of_dvd hLM hP_dvd
  have h1 : L * (M / (L * P)) = M / P := by
    obtain ⟨k, hk⟩ := hLPM
    have hL0 : 0 < L := Nat.pos_of_dvd_of_pos hLM hM
    have hLP0 : 0 < L * P := Nat.mul_pos hL0 hP
    have hdivP : L * P * k / P = L * k := by
      rw [mul_assoc, mul_comm P k, ← mul_assoc, Nat.mul_div_cancel _ hP]
    rw [hk, Nat.mul_div_cancel_left k hLP0, hdivP]
  have h2 : d₁ * d₂ = d₁.gcd d₂ * L := (Nat.gcd_mul_lcm d₁ d₂).symm
  exact_mod_cast calc
    (M / (L * P)) * (d₁ * d₂) = (M / (L * P)) * (d₁.gcd d₂ * L) := by rw [h2]
    _ = (L * (M / (L * P))) * d₁.gcd d₂ := by ring
    _ = (M / P) * d₁.gcd d₂ := by rw [h1]

private theorem sum_moebius_divisors_dvd (q k : ℕ) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    (∑ d ∈ q.divisors.filter (fun d => k ∣ d), μ (q / d)) = if k = q then (1 : ℤ) else 0 := by
  by_cases hkq : k ∣ q
  · have hbij :
        (∑ d ∈ q.divisors.filter (fun d => k ∣ d), μ (q / d)) =
          ∑ r ∈ (q / k).divisors, μ r := by
      refine sum_bij' (fun d _ => q / d) (fun r _ => k * ((q / k) / r)) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hdq, hkd⟩ := mem_filter.mp hd
        have hdq' := (Nat.mem_divisors.mp hdq).1
        have hrd : q / d ∣ q / k := by
          apply Nat.dvd_div_of_mul_dvd
          have h1 : (q / d) * k ∣ (q / d) * d := Nat.mul_dvd_mul_left (q / d) hkd
          rw [Nat.div_mul_cancel hdq'] at h1
          simpa [mul_comm] using h1
        exact Nat.mem_divisors.mpr ⟨hrd, (Nat.div_pos (Nat.le_of_dvd hq hkq) hk).ne'⟩
      · intro r hr
        obtain ⟨hrqk, _⟩ := Nat.mem_divisors.mp hr
        have hmul : k * ((q / k) / r) ∣ q := by
          have h1 : (q / k) / r ∣ q / k := Nat.div_dvd_of_dvd hrqk
          calc k * ((q / k) / r) ∣ k * (q / k) := Nat.mul_dvd_mul_left k h1
            _ = q := Nat.mul_div_cancel' hkq
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmul, by omega⟩, dvd_mul_right k _⟩
      · intro d hd
        obtain ⟨hdq, hkd⟩ := mem_filter.mp hd
        have hdq' := (Nat.mem_divisors.mp hdq).1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq' hq
        have hrd : q / d ∣ q / k := by
          apply Nat.dvd_div_of_mul_dvd
          have h1 : (q / d) * k ∣ (q / d) * d := Nat.mul_dvd_mul_left (q / d) hkd
          rw [Nat.div_mul_cancel hdq'] at h1
          simpa [mul_comm] using h1
        have hrpos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq') hdpos
        apply Nat.mul_left_cancel hrpos
        calc (q / d) * (k * ((q / k) / (q / d)))
            = k * ((q / d) * ((q / k) / (q / d))) := by ring
          _ = k * (q / k) := by rw [Nat.mul_div_cancel' hrd]
          _ = q := Nat.mul_div_cancel' hkq
          _ = (q / d) * d := (Nat.div_mul_cancel hdq').symm
      · intro r hr
        have hrqk := (Nat.mem_divisors.mp hr).1
        have hqkpos : 0 < q / k := Nat.div_pos (Nat.le_of_dvd hq hkq) hk
        have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrqk hqkpos
        have hmul : k * ((q / k) / r) ∣ q := by
          calc k * ((q / k) / r) ∣ k * (q / k) := Nat.mul_dvd_mul_left k (Nat.div_dvd_of_dvd hrqk)
            _ = q := Nat.mul_div_cancel' hkq
        have hdpos : 0 < k * ((q / k) / r) := by
          exact Nat.mul_pos hk (Nat.div_pos (Nat.le_of_dvd hqkpos hrqk) hrpos)
        apply Nat.mul_left_cancel hdpos
        calc (k * ((q / k) / r)) * (q / (k * ((q / k) / r)))
            = q := Nat.mul_div_cancel' hmul
          _ = k * (q / k) := (Nat.mul_div_cancel' hkq).symm
          _ = k * (((q / k) / r) * r) := by rw [Nat.div_mul_cancel hrqk]
          _ = (k * ((q / k) / r)) * r := by ring
      · intro _ _; rfl
    rw [hbij, sum_moebius_divisors_int]
    have hiff : q / k = 1 ↔ k = q := by
      constructor
      · intro h
        have := Nat.mul_div_cancel' hkq
        rw [h, mul_one] at this
        exact this
      · intro h; subst h; exact Nat.div_self hq
    rw [if_congr hiff rfl rfl]
  · have hemp : q.divisors.filter (fun d => k ∣ d) = ∅ := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, notMem_empty, iff_false]
      rintro ⟨⟨hdq, _⟩, hkd⟩
      exact hkq (hkd.trans hdq)
    have hne : k ≠ q := fun h => hkq (h ▸ dvd_refl q)
    rw [hemp, sum_empty, if_neg hne]

/-! ### 1B. Ramanujan orthogonality, `P`-sifted & full superclass Parseval -/

theorem ramanujan_orthogonality {M q₁ q₂ : ℕ} (hM : 1 ≤ M) (h1 : q₁ ∣ M) (h2 : q₂ ∣ M) :
    (∑ n ∈ Icc 1 M, ramanujanSum q₁ n * ramanujanSum q₂ n) =
      if q₁ = q₂ then (M : ℤ) * (Nat.totient q₁ : ℤ) else 0 := by
  have hq1 : 1 ≤ q₁ := Nat.pos_of_dvd_of_pos h1 hM
  have hq2 : 1 ≤ q₂ := Nat.pos_of_dvd_of_pos h2 hM
  simp_rw [ramanujanSum_eq_sum_divisors]
  have hterm (n : ℕ) :
      (∑ d₁ ∈ q₁.divisors, if d₁ ∣ n then (d₁ : ℤ) * μ (q₁ / d₁) else 0) *
        (∑ d₂ ∈ q₂.divisors, if d₂ ∣ n then (d₂ : ℤ) * μ (q₂ / d₂) else 0) =
      ∑ x ∈ q₁.divisors ×ˢ q₂.divisors,
        if Nat.lcm x.1 x.2 ∣ n then
          ((x.1 : ℤ) * μ (q₁ / x.1)) * ((x.2 : ℤ) * μ (q₂ / x.2))
        else 0 := by
    rw [sum_mul_sum, ← sum_product']
    apply sum_congr rfl
    intro x _
    by_cases hx1 : x.1 ∣ n <;> by_cases hx2 : x.2 ∣ n
    · rw [if_pos hx1, if_pos hx2, if_pos (Nat.lcm_dvd hx1 hx2)]
    · rw [if_pos hx1, if_neg hx2, if_neg (fun h => hx2 ((Nat.dvd_lcm_right x.1 x.2).trans h)),
        mul_zero]
    · rw [if_neg hx1, if_pos hx2, if_neg (fun h => hx1 ((Nat.dvd_lcm_left x.1 x.2).trans h)),
        zero_mul]
    · rw [if_neg hx1, if_neg hx2, if_neg (fun h => hx1 ((Nat.dvd_lcm_left x.1 x.2).trans h)),
        zero_mul]
  simp_rw [hterm]
  rw [sum_comm]
  have hcard (x : ℕ × ℕ) (hx : x ∈ q₁.divisors ×ˢ q₂.divisors) :
      (∑ n ∈ Icc 1 M,
          if Nat.lcm x.1 x.2 ∣ n then
            ((x.1 : ℤ) * μ (q₁ / x.1)) * ((x.2 : ℤ) * μ (q₂ / x.2))
          else 0) =
        (M : ℤ) * (μ (q₁ / x.1) * μ (q₂ / x.2) * ((x.1.gcd x.2 : ℕ) : ℤ)) := by
    obtain ⟨hx1, hx2⟩ := mem_product.mp hx
    have hd1 : x.1 ∣ M := (Nat.mem_divisors.mp hx1).1.trans h1
    have hd2 : x.2 ∣ M := (Nat.mem_divisors.mp hx2).1.trans h2
    have hx1pos : 1 ≤ x.1 := Nat.pos_of_dvd_of_pos hd1 hM
    have hx2pos : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hd2 hM
    have hLpos : 1 ≤ Nat.lcm x.1 x.2 := Nat.pos_of_dvd_of_pos (Nat.lcm_dvd hd1 hd2) hM
    have hsumc :
        (∑ n ∈ Icc 1 M,
            if Nat.lcm x.1 x.2 ∣ n then
              ((x.1 : ℤ) * μ (q₁ / x.1)) * ((x.2 : ℤ) * μ (q₂ / x.2))
            else 0) =
          (((Icc 1 M).filter (fun n => Nat.lcm x.1 x.2 ∣ n ∧ n.Coprime 1)).card : ℤ) *
            (((x.1 : ℤ) * μ (q₁ / x.1)) * ((x.2 : ℤ) * μ (q₂ / x.2))) := by
      have hfeq : (Icc 1 M).filter (fun n => Nat.lcm x.1 x.2 ∣ n ∧ n.Coprime 1) =
          (Icc 1 M).filter (fun n => Nat.lcm x.1 x.2 ∣ n) := by
        ext n; simp
      rw [hfeq, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [hsumc, card_Icc_dvd_coprime hLpos (le_refl 1) (Nat.lcm_dvd hd1 hd2) (one_dvd M)
      (Nat.coprime_one_right _)]
    have hgml := gcd_mul_div_lcm M x.1 x.2 1 hM (le_refl 1) (one_dvd M) hd1 hd2
      (Nat.coprime_one_right _) (Nat.coprime_one_right _)
    simp only [mul_one, Nat.totient_one] at hgml ⊢
    calc
      ((M / Nat.lcm x.1 x.2 : ℕ) : ℤ) * (((x.1 : ℤ) * μ (q₁ / x.1)) * ((x.2 : ℤ) * μ (q₂ / x.2)))
          = ((M / Nat.lcm x.1 x.2 : ℕ) : ℤ) * ((x.1 : ℤ) * (x.2 : ℤ)) *
              (μ (q₁ / x.1) * μ (q₂ / x.2)) := by ring
      _ = ((M : ℤ) * ((x.1.gcd x.2 : ℕ) : ℤ)) * (μ (q₁ / x.1) * μ (q₂ / x.2)) := by
            rw [hgml, Nat.div_one]
      _ = (M : ℤ) * (μ (q₁ / x.1) * μ (q₂ / x.2) * ((x.1.gcd x.2 : ℕ) : ℤ)) := by ring
  rw [sum_congr rfl hcard, ← mul_sum]
  have hgcd_sum (x : ℕ × ℕ) (hx : x ∈ q₁.divisors ×ˢ q₂.divisors) :
      μ (q₁ / x.1) * μ (q₂ / x.2) * ((x.1.gcd x.2 : ℕ) : ℤ) =
        ∑ k ∈ Icc 1 M,
          if k ∣ x.1 ∧ k ∣ x.2 then
            (Nat.totient k : ℤ) * μ (q₁ / x.1) * μ (q₂ / x.2)
          else 0 := by
    obtain ⟨hx1, hx2⟩ := mem_product.mp hx
    have hd1 : x.1 ∣ M := (Nat.mem_divisors.mp hx1).1.trans h1
    have hd2 : x.2 ∣ M := (Nat.mem_divisors.mp hx2).1.trans h2
    have hfilt : (Icc 1 M).filter (fun k => k ∣ x.1 ∧ k ∣ x.2) = (x.1.gcd x.2).divisors := by
      ext k
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hk1, _⟩, hk1d, hk2d⟩
        exact ⟨⟨hk1d, hk2d⟩, (Nat.gcd_pos_of_pos_left x.2 (Nat.pos_of_dvd_of_pos hd1 hM)).ne'⟩
      · rintro ⟨⟨hk1d, hk2d⟩, hgnz⟩
        have hpos : 0 < k := Nat.pos_of_dvd_of_pos (hk1d.trans hd1) hM
        exact ⟨⟨hpos, Nat.le_of_dvd hM (hk1d.trans hd1)⟩, hk1d, hk2d⟩
    rw [← sum_filter, hfilt]
    have htot : (∑ k ∈ (x.1.gcd x.2).divisors, (Nat.totient k : ℤ)) = ((x.1.gcd x.2 : ℕ) : ℤ) := by
      exact_mod_cast Nat.sum_totient (x.1.gcd x.2)
    calc
      μ (q₁ / x.1) * μ (q₂ / x.2) * ((x.1.gcd x.2 : ℕ) : ℤ)
          = (μ (q₁ / x.1) * μ (q₂ / x.2)) * ∑ k ∈ (x.1.gcd x.2).divisors, (Nat.totient k : ℤ) := by
              rw [htot]
      _ = ∑ k ∈ (x.1.gcd x.2).divisors, (Nat.totient k : ℤ) * μ (q₁ / x.1) * μ (q₂ / x.2) := by
            rw [mul_sum]
            refine sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl hgcd_sum, sum_comm]
  have hk_inner (k : ℕ) (hk : k ∈ Icc 1 M) :
      (∑ x ∈ q₁.divisors ×ˢ q₂.divisors,
          if k ∣ x.1 ∧ k ∣ x.2 then (Nat.totient k : ℤ) * μ (q₁ / x.1) * μ (q₂ / x.2) else 0) =
        (Nat.totient k : ℤ) *
          (∑ d₁ ∈ q₁.divisors.filter (fun d => k ∣ d), μ (q₁ / d₁)) *
          (∑ d₂ ∈ q₂.divisors.filter (fun d => k ∣ d), μ (q₂ / d₂)) := by
    rw [mul_assoc (Nat.totient k : ℤ), sum_filter, sum_filter, sum_mul_sum, ← sum_product', mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hkx1 : k ∣ x.1 <;> by_cases hkx2 : k ∣ x.2
    · rw [if_pos ⟨hkx1, hkx2⟩, if_pos hkx1, if_pos hkx2]; ring
    · rw [if_neg (fun h => hkx2 h.2), if_pos hkx1, if_neg hkx2]; ring
    · rw [if_neg (fun h => hkx1 h.1), if_neg hkx1, if_pos hkx2]; ring
    · rw [if_neg (fun h => hkx1 h.1), if_neg hkx1, if_neg hkx2]; ring
  rw [sum_congr rfl hk_inner]
  have hclean (k : ℕ) (hk : k ∈ Icc 1 M) :
      (Nat.totient k : ℤ) *
          (∑ d₁ ∈ q₁.divisors.filter (fun d => k ∣ d), μ (q₁ / d₁)) *
          (∑ d₂ ∈ q₂.divisors.filter (fun d => k ∣ d), μ (q₂ / d₂)) =
        if k = q₁ then (if q₁ = q₂ then (Nat.totient q₁ : ℤ) else 0) else 0 := by
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    rw [sum_moebius_divisors_dvd q₁ k hq1 hk1, sum_moebius_divisors_dvd q₂ k hq2 hk1]
    by_cases ha : k = q₁ <;> by_cases hb : k = q₂
    · rw [if_pos ha, if_pos hb, if_pos ha, if_pos (ha.symm.trans hb), ha]; ring
    · rw [if_pos ha, if_neg hb, if_pos ha, if_neg (fun h => hb (ha.trans h))]; ring
    · rw [if_neg ha, if_pos hb, if_neg ha]; ring
    · rw [if_neg ha, if_neg hb, if_neg ha]; ring
  rw [sum_congr rfl hclean]
  have hq1_mem : q₁ ∈ Icc 1 M := mem_Icc.mpr ⟨hq1, Nat.le_of_dvd hM h1⟩
  rw [sum_ite_eq', if_pos hq1_mem]
  split_ifs <;> ring

theorem p_sifted_superclass_parseval (N P M : ℕ)
    (hP : 1 ≤ P) (_hP6 : P.Coprime 6) (hM : 1 ≤ M) (hPM : P ∣ M)
    (hBM : ∀ q ∈ denominatorBand N, q ∣ M) :
    (∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime P), bandRamanujan N n ^ 2) =
      ((M / P : ℕ) : ℤ) * (Nat.totient P : ℤ) *
        ∑ k ∈ (Icc 1 N).filter (fun k => k.Coprime (6 * P)),
          (Nat.totient k : ℤ) * smoothBandMoebius N P k ^ 2 := by
  let B := denominatorBand N
  let D := B.sigma fun q => q.divisors
  have hband (n : ℕ) :
      bandRamanujan N n =
        ∑ t ∈ D, if t.2 ∣ n then (t.2 : ℤ) * μ (t.1 / t.2) else 0 := by
    unfold bandRamanujan
    simp_rw [ramanujanSum_eq_sum_divisors]
    unfold D B
    rw [sum_sigma]
  have hsq (n : ℕ) :
      bandRamanujan N n ^ 2 =
        ∑ z ∈ D ×ˢ D,
          if Nat.lcm z.1.2 z.2.2 ∣ n then
            ((z.1.2 : ℤ) * μ (z.1.1 / z.1.2)) * ((z.2.2 : ℤ) * μ (z.2.1 / z.2.2))
          else 0 := by
    rw [hband n, pow_two, sum_mul_sum, ← sum_product']
    apply sum_congr rfl
    intro z _
    by_cases h1 : z.1.2 ∣ n <;> by_cases h2 : z.2.2 ∣ n
    · rw [if_pos h1, if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 ((Nat.dvd_lcm_right _ _).trans h)), mul_zero]
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 ((Nat.dvd_lcm_left _ _).trans h)), zero_mul]
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 ((Nat.dvd_lcm_left _ _).trans h)), zero_mul]
  simp_rw [hsq]
  rw [sum_comm]
  have hpair (z : (Σ _ : ℕ, ℕ) × (Σ _ : ℕ, ℕ)) (hz : z ∈ D ×ˢ D) :
      (∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime P),
          if Nat.lcm z.1.2 z.2.2 ∣ n then
            ((z.1.2 : ℤ) * μ (z.1.1 / z.1.2)) * ((z.2.2 : ℤ) * μ (z.2.1 / z.2.2))
          else 0) =
        ((M / P : ℕ) : ℤ) * (Nat.totient P : ℤ) *
          if z.1.2.Coprime P ∧ z.2.2.Coprime P then
            μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2) * ((z.1.2.gcd z.2.2 : ℕ) : ℤ)
          else 0 := by
    obtain ⟨hz1, hz2⟩ := mem_product.mp hz
    obtain ⟨hq1B, hd1⟩ := mem_sigma.mp hz1
    obtain ⟨hq2B, hd2⟩ := mem_sigma.mp hz2
    have hq1M : z.1.1 ∣ M := hBM z.1.1 hq1B
    have hq2M : z.2.1 ∣ M := hBM z.2.1 hq2B
    have hd1M : z.1.2 ∣ M := (Nat.mem_divisors.mp hd1).1.trans hq1M
    have hd2M : z.2.2 ∣ M := (Nat.mem_divisors.mp hd2).1.trans hq2M
    have hLM : Nat.lcm z.1.2 z.2.2 ∣ M := Nat.lcm_dvd hd1M hd2M
    have hL1 : 1 ≤ Nat.lcm z.1.2 z.2.2 := Nat.pos_of_dvd_of_pos hLM hM
    have hsumf :
        (∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime P),
            if Nat.lcm z.1.2 z.2.2 ∣ n then
              ((z.1.2 : ℤ) * μ (z.1.1 / z.1.2)) * ((z.2.2 : ℤ) * μ (z.2.1 / z.2.2))
            else 0) =
          (((Icc 1 M).filter (fun n => Nat.lcm z.1.2 z.2.2 ∣ n ∧ n.Coprime P)).card : ℤ) *
            (((z.1.2 : ℤ) * μ (z.1.1 / z.1.2)) * ((z.2.2 : ℤ) * μ (z.2.1 / z.2.2))) := by
      have hfeq : ((Icc 1 M).filter (fun n => n.Coprime P)).filter (fun n => Nat.lcm z.1.2 z.2.2 ∣ n) =
          (Icc 1 M).filter (fun n => Nat.lcm z.1.2 z.2.2 ∣ n ∧ n.Coprime P) := by
        ext n; simp only [mem_filter]; tauto
      rw [← sum_filter, hfeq, sum_const, nsmul_eq_mul]
    rw [hsumf]
    by_cases hcop : z.1.2.Coprime P ∧ z.2.2.Coprime P
    · rw [if_pos hcop, card_Icc_dvd_coprime hL1 hP hLM hPM
        ((hcop.1.mul_left hcop.2).coprime_dvd_left (Nat.lcm_dvd_mul z.1.2 z.2.2))]
      have hgml := gcd_mul_div_lcm M z.1.2 z.2.2 P hM hP hPM hd1M hd2M hcop.1 hcop.2
      push_cast
      calc
        ((M / (Nat.lcm z.1.2 z.2.2 * P) : ℕ) : ℤ) * (Nat.totient P : ℤ) *
            (((z.1.2 : ℤ) * μ (z.1.1 / z.1.2)) * ((z.2.2 : ℤ) * μ (z.2.1 / z.2.2)))
            = (Nat.totient P : ℤ) *
                (((M / (Nat.lcm z.1.2 z.2.2 * P) : ℕ) : ℤ) * ((z.1.2 : ℤ) * (z.2.2 : ℤ))) *
                (μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2)) := by ring
        _ = (Nat.totient P : ℤ) * (((M / P : ℕ) : ℤ) * ((z.1.2.gcd z.2.2 : ℕ) : ℤ)) *
              (μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2)) := by rw [hgml]
        _ = ((M / P : ℕ) : ℤ) * (Nat.totient P : ℤ) *
              (μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2) * ((z.1.2.gcd z.2.2 : ℕ) : ℤ)) := by ring
    · rw [if_neg hcop]
      have hemp : (Icc 1 M).filter (fun n => Nat.lcm z.1.2 z.2.2 ∣ n ∧ n.Coprime P) = ∅ := by
        ext n
        simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨_, hLn, hnP⟩
        have hLc : (Nat.lcm z.1.2 z.2.2).Coprime P := hnP.coprime_dvd_left hLn
        exact hcop ⟨hLc.coprime_dvd_left (Nat.dvd_lcm_left _ _),
          hLc.coprime_dvd_left (Nat.dvd_lcm_right _ _)⟩
      rw [hemp, card_empty]
      simp
  rw [sum_congr rfl hpair, ← mul_sum]
  congr 1
  let K := (Icc 1 N).filter (fun k => k.Coprime (6 * P))
  have hgcd_k (z : (Σ _ : ℕ, ℕ) × (Σ _ : ℕ, ℕ)) (hz : z ∈ D ×ˢ D) :
      (if z.1.2.Coprime P ∧ z.2.2.Coprime P then
          μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2) * ((z.1.2.gcd z.2.2 : ℕ) : ℤ)
        else 0) =
        ∑ k ∈ K,
          if (k ∣ z.1.2 ∧ z.1.2.Coprime P) ∧ (k ∣ z.2.2 ∧ z.2.2.Coprime P) then
            (Nat.totient k : ℤ) * μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2)
          else 0 := by
    obtain ⟨hz1, hz2⟩ := mem_product.mp hz
    obtain ⟨hq1B, hd1⟩ := mem_sigma.mp hz1
    obtain ⟨hq2B, hd2⟩ := mem_sigma.mp hz2
    have hq1_dvd : z.1.2 ∣ z.1.1 := (Nat.mem_divisors.mp hd1).1
    have hq1_mem := mem_filter.mp hq1B
    have hq1_Icc := mem_Icc.mp hq1_mem.1
    have hq1_6 : z.1.1.Coprime 6 := hq1_mem.2.2
    have hd1_6 : z.1.2.Coprime 6 := hq1_6.coprime_dvd_left hq1_dvd
    by_cases hcop : z.1.2.Coprime P ∧ z.2.2.Coprime P
    · rw [if_pos hcop]
      have hfilt : K.filter (fun k => k ∣ z.1.2 ∧ k ∣ z.2.2) = (z.1.2.gcd z.2.2).divisors := by
        ext k
        simp only [K, mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨_, _⟩, hk1, hk2⟩
          have hd1pos : 0 < z.1.2 := Nat.pos_of_dvd_of_pos hq1_dvd hq1_Icc.1
          exact ⟨⟨hk1, hk2⟩, (Nat.gcd_pos_of_pos_left z.2.2 hd1pos).ne'⟩
        · rintro ⟨⟨hk1, hk2⟩, _⟩
          have hd1pos : 0 < z.1.2 := Nat.pos_of_dvd_of_pos hq1_dvd hq1_Icc.1
          have hkpos : 1 ≤ k := Nat.pos_of_dvd_of_pos hk1 hd1pos
          have hkN : k ≤ N := (Nat.le_of_dvd hq1_Icc.1 (hk1.trans hq1_dvd)).trans hq1_Icc.2
          have hk6P : k.Coprime (6 * P) :=
            Nat.coprime_mul_iff_right.mpr ⟨hd1_6.coprime_dvd_left hk1, hcop.1.coprime_dvd_left hk1⟩
          exact ⟨⟨⟨hkpos, hkN⟩, hk6P⟩, hk1, hk2⟩
      have hite :
          (∑ k ∈ K, if (k ∣ z.1.2 ∧ z.1.2.Coprime P) ∧ (k ∣ z.2.2 ∧ z.2.2.Coprime P) then
              (Nat.totient k : ℤ) * μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2) else 0) =
            ∑ k ∈ K.filter (fun k => k ∣ z.1.2 ∧ k ∣ z.2.2),
              (Nat.totient k : ℤ) * μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2) := by
        rw [sum_filter (s := K)]
        apply sum_congr rfl
        intro k _
        by_cases hk1 : k ∣ z.1.2 <;> by_cases hk2 : k ∣ z.2.2 <;> simp [hk1, hk2, hcop.1, hcop.2]
      rw [hite, hfilt]
      have htot : (∑ k ∈ (z.1.2.gcd z.2.2).divisors, (Nat.totient k : ℤ)) = ((z.1.2.gcd z.2.2 : ℕ) : ℤ) := by
        exact_mod_cast Nat.sum_totient (z.1.2.gcd z.2.2)
      calc
        μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2) * ((z.1.2.gcd z.2.2 : ℕ) : ℤ)
            = (μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2)) *
                ∑ k ∈ (z.1.2.gcd z.2.2).divisors, (Nat.totient k : ℤ) := by rw [htot]
        _ = ∑ k ∈ (z.1.2.gcd z.2.2).divisors,
              (Nat.totient k : ℤ) * μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2) := by
              rw [mul_sum]
              refine sum_congr rfl fun k _ => by ring
    · rw [if_neg hcop]
      symm
      apply sum_eq_zero
      intro k _
      rw [if_neg (fun h => hcop ⟨h.1.2, h.2.2⟩)]
  rw [sum_congr rfl hgcd_k, sum_comm]
  apply sum_congr rfl
  intro k hk
  have hfactor :
      (∑ z ∈ D ×ˢ D,
          if (k ∣ z.1.2 ∧ z.1.2.Coprime P) ∧ (k ∣ z.2.2 ∧ z.2.2.Coprime P) then
            (Nat.totient k : ℤ) * μ (z.1.1 / z.1.2) * μ (z.2.1 / z.2.2)
          else 0) =
        (Nat.totient k : ℤ) *
          (∑ t ∈ D.filter (fun t => k ∣ t.2 ∧ t.2.Coprime P), μ (t.1 / t.2)) ^ 2 := by
    rw [pow_two, sum_filter, sum_mul_sum, ← sum_product', mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases h1 : k ∣ z.1.2 ∧ z.1.2.Coprime P <;> by_cases h2 : k ∣ z.2.2 ∧ z.2.2.Coprime P
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
    · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1, if_pos h2]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1, if_neg h2]; ring
  rw [hfactor]
  congr 2
  obtain ⟨hkIcc, hk6P⟩ := mem_filter.mp hk
  have hk1 : 1 ≤ k := (mem_Icc.mp hkIcc).1
  have hk6 : k.Coprime 6 := (Nat.coprime_mul_iff_right.mp hk6P).1
  have hkP : k.Coprime P := (Nat.coprime_mul_iff_right.mp hk6P).2
  let U := (Icc 1 (N / k)).filter (fun u => N < 2 * k * u ∧ u.Coprime 6)
  let D₂ := U.sigma fun u => u.divisors.filter (fun r => r.Coprime P)
  have hbij :
      (∑ t ∈ D.filter (fun t => k ∣ t.2 ∧ t.2.Coprime P), μ (t.1 / t.2)) =
        ∑ w ∈ D₂, μ (w.1 / w.2) := by
    refine sum_bij'
      (fun t _ => ⟨t.1 / k, t.2 / k⟩)
      (fun w _ => ⟨k * w.1, k * w.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htD, hkt2, ht2P⟩ := mem_filter.mp ht
      obtain ⟨hqB, hd⟩ := mem_sigma.mp htD
      obtain ⟨hqIcc, hNq, hq6⟩ := mem_filter.mp hqB
      obtain ⟨hq1, hqN⟩ := mem_Icc.mp hqIcc
      have hdq : t.2 ∣ t.1 := (Nat.mem_divisors.mp hd).1
      have hkq : k ∣ t.1 := hkt2.trans hdq
      have hu_eq : k * (t.1 / k) = t.1 := Nat.mul_div_cancel' hkq
      have hr_eq : k * (t.2 / k) = t.2 := Nat.mul_div_cancel' hkt2
      have hu1 : 1 ≤ t.1 / k := by
        rw [Nat.le_div_iff_mul_le hk1, one_mul]; exact Nat.le_of_dvd hq1 hkq
      have huN : t.1 / k ≤ N / k := Nat.div_le_div_right hqN
      have hNu : N < 2 * k * (t.1 / k) := by
        rw [mul_assoc, hu_eq]; exact hNq
      have hu6 : (t.1 / k).Coprime 6 := by
        rw [← hu_eq] at hq6; exact (Nat.coprime_mul_iff_left.mp hq6).2
      have hru : t.2 / k ∣ t.1 / k := by
        rw [← hu_eq, ← hr_eq] at hdq
        exact (Nat.mul_dvd_mul_iff_left hk1).mp hdq
      have hrP : (t.2 / k).Coprime P := by
        rw [← hr_eq] at ht2P; exact (Nat.coprime_mul_iff_left.mp ht2P).2
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu1, huN⟩, hNu, hu6⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hru, Nat.ne_of_gt hu1⟩, hrP⟩⟩
    · intro w hw
      obtain ⟨huU, hr⟩ := mem_sigma.mp hw
      obtain ⟨huIcc, hNu, hu6⟩ := mem_filter.mp huU
      obtain ⟨hu1, huN⟩ := mem_Icc.mp huIcc
      obtain ⟨hrd, hrP⟩ := mem_filter.mp hr
      have hru : w.2 ∣ w.1 := (Nat.mem_divisors.mp hrd).1
      have hq1 : 1 ≤ k * w.1 := Nat.mul_pos hk1 hu1
      have hqN : k * w.1 ≤ N := (Nat.mul_le_mul_left k huN).trans (Nat.mul_div_le N k)
      have hNq : N < 2 * (k * w.1) := by rw [← mul_assoc]; exact hNu
      have hq6 : (k * w.1).Coprime 6 := Nat.coprime_mul_iff_left.mpr ⟨hk6, hu6⟩
      have hdq : k * w.2 ∣ k * w.1 := Nat.mul_dvd_mul_left k hru
      have hdP : (k * w.2).Coprime P := Nat.coprime_mul_iff_left.mpr ⟨hkP, hrP⟩
      exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1, hqN⟩, hNq, hq6⟩,
        Nat.mem_divisors.mpr ⟨hdq, Nat.ne_of_gt hq1⟩⟩, dvd_mul_right k w.2, hdP⟩
    · intro t ht
      obtain ⟨htD, hkt2, _⟩ := mem_filter.mp ht
      obtain ⟨hqB, hd⟩ := mem_sigma.mp htD
      have hdq : t.2 ∣ t.1 := (Nat.mem_divisors.mp hd).1
      rcases t with ⟨q, d⟩
      exact Sigma.ext (Nat.mul_div_cancel' (hkt2.trans hdq)) (heq_of_eq (Nat.mul_div_cancel' hkt2))
    · intro w _
      rcases w with ⟨u, r⟩
      exact Sigma.ext (Nat.mul_div_cancel_left u hk1) (heq_of_eq (Nat.mul_div_cancel_left r hk1))
    · intro t ht
      obtain ⟨htD, hkt2, _⟩ := mem_filter.mp ht
      obtain ⟨hqB, hd⟩ := mem_sigma.mp htD
      have hqIcc := mem_Icc.mp (mem_filter.mp hqB).1
      have hdq : t.2 ∣ t.1 := (Nat.mem_divisors.mp hd).1
      have hkq : k ∣ t.1 := hkt2.trans hdq
      have ht2pos : 0 < t.2 := Nat.pos_of_dvd_of_pos hdq hqIcc.1
      have hdiv_eq : (t.1 / k) / (t.2 / k) = t.1 / t.2 := by
        have hkpos : 0 < k := hk1
        have hrpos : 0 < t.2 / k := Nat.div_pos (Nat.le_of_dvd ht2pos hkt2) hkpos
        apply Nat.mul_left_cancel hrpos
        have hmul : (t.2 / k) * ((t.1 / k) / (t.2 / k)) = t.1 / k := by
          apply Nat.mul_div_cancel'
          rw [← Nat.mul_dvd_mul_iff_left hkpos, Nat.mul_div_cancel' hkt2, Nat.mul_div_cancel' hkq]
          exact hdq
        rw [hmul]
        apply Nat.mul_left_cancel hkpos
        rw [Nat.mul_div_cancel' hkq, ← mul_assoc, Nat.mul_div_cancel' hkt2, Nat.mul_div_cancel' hdq]
      rw [hdiv_eq]
  rw [hbij]
  unfold D₂
  rw [sum_sigma]
  have hinner (u : ℕ) (hu : u ∈ U) :
      (∑ r ∈ u.divisors.filter (fun r => r.Coprime P), μ (u / r)) =
        if ∀ p ∈ u.primeFactors, p ∣ P then μ u else 0 :=
    sum_moebius_coprime_divisors u P (mem_Icc.mp (mem_filter.mp hu).1).1
  rw [sum_congr rfl hinner, ← sum_filter]
  unfold smoothBandMoebius U
  congr 1
  ext u
  simp only [mem_filter, mem_Icc]
  tauto

theorem full_superclass_parseval (N M : ℕ) (hM : 1 ≤ M)
    (hBM : ∀ q ∈ denominatorBand N, q ∣ M) :
    (∑ g ∈ M.divisors, (Nat.totient (M / g) : ℤ) * bandRamanujan N g ^ 2) =
      (M : ℤ) * ∑ q ∈ denominatorBand N, (Nat.totient q : ℤ) := by
  have hmaps : ∀ n ∈ Icc 1 M, n.gcd M ∈ M.divisors := fun n _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n M, by omega⟩
  have hgrp :
      (∑ n ∈ Icc 1 M, bandRamanujan N n ^ 2) =
        ∑ g ∈ M.divisors, (Nat.totient (M / g) : ℤ) * bandRamanujan N g ^ 2 := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl
    intro g hg
    have hgM : g ∣ M := (Nat.mem_divisors.mp hg).1
    have hconst (n : ℕ) (hn : n ∈ (Icc 1 M).filter (fun n => n.gcd M = g)) :
        bandRamanujan N n ^ 2 = bandRamanujan N g ^ 2 := by
      rw [bandRamanujan_eq_of_gcd hBM n, (mem_filter.mp hn).2]
    rw [sum_congr rfl hconst, sum_const, card_superclass hM hgM, nsmul_eq_mul]
  have horth :
      (∑ n ∈ Icc 1 M, bandRamanujan N n ^ 2) =
        (M : ℤ) * ∑ q ∈ denominatorBand N, (Nat.totient q : ℤ) := by
    unfold bandRamanujan
    simp_rw [pow_two, sum_mul_sum]
    rw [sum_comm]
    have hq1 (q₁ : ℕ) (hq₁ : q₁ ∈ denominatorBand N) :
        (∑ n ∈ Icc 1 M, ∑ q₂ ∈ denominatorBand N, ramanujanSum q₁ n * ramanujanSum q₂ n) =
          (M : ℤ) * (Nat.totient q₁ : ℤ) := by
      rw [sum_comm]
      have hq2 (q₂ : ℕ) (hq₂ : q₂ ∈ denominatorBand N) :
          (∑ n ∈ Icc 1 M, ramanujanSum q₁ n * ramanujanSum q₂ n) =
            if q₁ = q₂ then (M : ℤ) * (Nat.totient q₁ : ℤ) else 0 :=
        ramanujan_orthogonality hM (hBM q₁ hq₁) (hBM q₂ hq₂)
      rw [sum_congr rfl hq2]
      have hite (q₂ : ℕ) :
          (if q₁ = q₂ then (M : ℤ) * (Nat.totient q₁ : ℤ) else 0) =
            if q₂ = q₁ then (M : ℤ) * (Nat.totient q₁ : ℤ) else 0 := by
        rw [if_congr eq_comm rfl rfl]
      simp_rw [hite]
      rw [sum_ite_eq', if_pos hq₁]
    rw [sum_congr rfl hq1, ← mul_sum]
  rw [← hgrp, horth]

theorem unit_superclass_energy_identity (N M : ℕ) (hM : 1 ≤ M)
    (hBM : ∀ q ∈ denominatorBand N, q ∣ M) :
    ((Nat.totient M : ℝ) / (M : ℝ)) * bandSum N ^ 2 +
        (∑ g ∈ M.divisors.erase 1,
          ((Nat.totient (M / g) : ℝ) / (M : ℝ)) * (bandRamanujan N g : ℝ) ^ 2) =
      ∑ q ∈ denominatorBand N, (Nat.totient q : ℝ) := by
  have h1mem : 1 ∈ M.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hsplit :
      (∑ g ∈ M.divisors, (Nat.totient (M / g) : ℝ) * (bandRamanujan N g : ℝ) ^ 2) =
        (Nat.totient M : ℝ) * bandSum N ^ 2 +
          ∑ g ∈ M.divisors.erase 1, (Nat.totient (M / g) : ℝ) * (bandRamanujan N g : ℝ) ^ 2 := by
    conv_lhs =>
      rw [← insert_erase h1mem, sum_insert (notMem_erase 1 M.divisors), Nat.div_one,
        bandRamanujan_one]
  have hcast :
      (∑ g ∈ M.divisors, (Nat.totient (M / g) : ℝ) * (bandRamanujan N g : ℝ) ^ 2) =
        (M : ℝ) * ∑ q ∈ denominatorBand N, (Nat.totient q : ℝ) := by
    exact_mod_cast full_superclass_parseval N M hM hBM
  have hMpos : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hdiv :
      (∑ g ∈ M.divisors, (Nat.totient (M / g) : ℝ) * (bandRamanujan N g : ℝ) ^ 2) / (M : ℝ) =
        ∑ q ∈ denominatorBand N, (Nat.totient q : ℝ) := by
    rw [hcast, mul_div_cancel_left₀ _ hMpos]
  rw [hsplit, add_div, sum_div] at hdiv
  convert hdiv using 2
  · ring
  · apply sum_congr rfl
    intro g _
    ring

theorem unitSuperclassEnergy_eq_bandSum_sq (N M : ℕ) (hM : 1 ≤ M)
    (hBM : ∀ q ∈ denominatorBand N, q ∣ M) :
    unitSuperclassEnergy N M = bandSum N ^ 2 := by
  have hphi : (Nat.totient M : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < M)).ne'
  have hMpos : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hid := unit_superclass_energy_identity N M hM hBM
  unfold unitSuperclassEnergy
  have hsub :
      (∑ q ∈ denominatorBand N, (Nat.totient q : ℝ)) -
          ∑ g ∈ M.divisors.erase 1,
            ((Nat.totient (M / g) : ℝ) / (M : ℝ)) * (bandRamanujan N g : ℝ) ^ 2 =
        ((Nat.totient M : ℝ) / (M : ℝ)) * bandSum N ^ 2 := by
    linarith [hid]
  rw [hsub]
  field_simp [hphi, hMpos]

/-- Unconditional equivalence: controlling the unit-superclass energy deficit
(total Ramanujan energy minus all non-unit superclasses) at `N^(1+ε)` is
equivalent to the cube-root García high-pair upper bound `H_Y(N) + N C(Y) ≤ C_ε N^(1+ε)`. -/
theorem superclass_deficit_iff_cube_root_upper_bound :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ M : ℕ, 1 ≤ M →
      (∀ q ∈ denominatorBand N, q ∣ M) →
        unitSuperclassEnergy N M ≤ C * (N : ℝ) ^ (1 + ε)) ↔
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let Y := Nat.nthRoot 3 N
      (∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y ≤
        C * (N : ℝ) ^ (1 + ε)) := by
  have hband_equiv :
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ M : ℕ, 1 ≤ M →
        (∀ q ∈ denominatorBand N, q ∣ M) →
          unitSuperclassEnergy N M ≤ C * (N : ℝ) ^ (1 + ε)) ↔
      (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
        |bandSum N| ≤ K * (N : ℝ) ^ (1 / 2 + ε)) := by
    constructor
    · intro hunit ε hε
      obtain ⟨C, hCpos, hC⟩ := hunit (2 * ε) (by linarith)
      refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hCpos, fun N hN => ?_⟩
      let M := N.factorial
      have hM : 1 ≤ M := Nat.factorial_pos N
      have hBM : ∀ q ∈ denominatorBand N, q ∣ M := fun q hq => by
        have hqIcc := mem_Icc.mp (mem_filter.mp hq).1
        exact Nat.dvd_factorial hqIcc.1 hqIcc.2
      have hsq : bandSum N ^ 2 ≤ C * (N : ℝ) ^ (1 + 2 * ε) := by
        rw [← unitSuperclassEnergy_eq_bandSum_sq N M hM hBM]
        exact hC N hN M hM hBM
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hCpos.le] at hsqrt
      have hrpow : Real.sqrt ((N : ℝ) ^ (1 + 2 * ε)) = (N : ℝ) ^ (1 / 2 + ε) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
        congr 1
        ring
      rwa [hrpow] at hsqrt
    · intro hband ε hε
      obtain ⟨K, hKpos, hK⟩ := hband (ε / 2) (by linarith)
      refine ⟨K ^ 2, by positivity, fun N hN M hM hBM => ?_⟩
      rw [unitSuperclassEnergy_eq_bandSum_sq N M hM hBM]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hK N hN) 2
      have hpow : ((N : ℝ) ^ (1 / 2 + ε / 2)) ^ (2 : ℕ) = (N : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
          show (1 / 2 + ε / 2) * (↑(2 : ℕ) : ℝ) = 1 + ε by push_cast; ring]
      rw [sq_abs, mul_pow, hpow] at hsq
      exact hsq
  exact hband_equiv.trans cube_root_upper_bound_iff_band_bound.symm

#print axioms ramanujanSum_eq_of_gcd_right
#print axioms bandRamanujan_eq_of_gcd
#print axioms card_superclass
#print axioms ramanujan_orthogonality
#print axioms p_sifted_superclass_parseval
#print axioms full_superclass_parseval
#print axioms unit_superclass_energy_identity
#print axioms unitSuperclassEnergy_eq_bandSum_sq
#print axioms superclass_deficit_iff_cube_root_upper_bound

end

end AtlasPairs.SupercharParseval
