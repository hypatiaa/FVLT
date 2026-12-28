import SurvivorBridge
import CommonFibre50
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial

open Finset ArithmeticFunction SurvivorBridge CommonFibre50
open scoped Classical

namespace WheelRefine51

noncomputable section

/-- Fibre of the anchored band `(X/2, X]` (squarefree, coprime to 6) with wheel-`W` core `m`. -/
def fibreW (X W m : ℕ) : Finset ℕ :=
  (band X).filter (fun n => n / Nat.gcd n W = m)

/-- Signed Möbius fibre sum at wheel `W` and core `m`. -/
def H_W (X W m : ℕ) : ℤ :=
  ∑ n ∈ fibreW X W m, moebius n

/-- Wheel-clipped Möbius sum `S_W(X, m)` depending only on `W` and the public ratio `X/m`. -/
def S_W (X W m : ℕ) : ℤ :=
  ∑ a ∈ W.divisors.filter (fun a => a.Coprime 6 ∧ X / 2 < a * m ∧ a * m ≤ X), moebius a

/-- Active core index set: positive squarefree `m ≤ X` coprime to `6 * W`. -/
def coreSet (X W : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter (fun m => Squarefree m ∧ m.Coprime (6 * W))

/-- Total L1 fibre mass `A(X, W) = ∑_{m ∈ coreSet X W} |H_W(X, W, m)|`. -/
def A_mass (X W : ℕ) : ℤ :=
  ∑ m ∈ coreSet X W, |H_W X W m|

/-- Pointwise merge gain for two integer fibre sums. -/
def pairGain (a b : ℤ) : ℤ :=
  |a| + |b| - |a + b|

/-- One-step merge gain when adjoining prime `q` to wheel `W`. -/
def mergeGain (X W q : ℕ) : ℤ :=
  ∑ m ∈ coreSet X (W * q), pairGain (H_W X W m) (H_W X W (q * m))

/-- Primes in `(X/2, X]` still outside `6 * W`. -/
def P_out (X W : ℕ) : Finset ℕ :=
  (Ioc (X / 2) X).filter (fun p => p.Prime ∧ p.Coprime (6 * W))

/-- Total signed band sum `V(X)`. -/
def V_band (X : ℕ) : ℤ :=
  ∑ n ∈ band X, moebius n

/-! ### 1. Squarefree necessity and non-factorial intermediate wheels -/

theorem non_squarefree_core_not_coprime :
    ¬ (25 / Nat.gcd 25 5).Coprime 5 := by
  decide

theorem intermediate_wheel_ne_factorial :
    ∀ y : ℕ, ¬ (∀ n : ℕ, Squarefree n → n.Coprime 6 → Nat.gcd n (Nat.factorial y) = Nat.gcd n 55) := by
  intro y hy
  by_cases h11 : 11 ≤ y
  · have h7 : 7 ≤ y := by omega
    have hsq7 : Squarefree 7 := (by decide : Nat.Prime 7).squarefree
    have hc7 : (7 : ℕ).Coprime 6 := by decide
    have heq := hy 7 hsq7 hc7
    have hdvd : 7 ∣ Nat.factorial y := (by decide : Nat.Prime 7).dvd_factorial.mpr h7
    have hg1 : Nat.gcd 7 (Nat.factorial y) = 7 := Nat.gcd_eq_left hdvd
    have hg2 : Nat.gcd 7 55 = 1 := by decide
    omega
  · have hsq11 : Squarefree 11 := (by decide : Nat.Prime 11).squarefree
    have hc11 : (11 : ℕ).Coprime 6 := by decide
    have heq := hy 11 hsq11 hc11
    have hndvd : ¬ 11 ∣ Nat.factorial y := by
      rw [(by decide : Nat.Prime 11).dvd_factorial]; omega
    have hg1 : Nat.gcd 11 (Nat.factorial y) = 1 :=
      ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr hndvd).gcd_eq_one
    have hg2 : Nat.gcd 11 55 = 11 := by decide
    omega

/-! ### 2. Basic fibre properties for general squarefree wheels -/

lemma mem_fibreW_props {X W m n : ℕ} (hn : n ∈ fibreW X W m) :
    Squarefree m ∧ m.Coprime (6 * W) ∧ 0 < m ∧ m ≤ X := by
  obtain ⟨hband, hm⟩ := mem_filter.mp hn
  obtain ⟨hIoc, hsq, hcop6⟩ := mem_filter.mp hband
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
  have hdvd_m : m ∣ n := by
    rw [← hm]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n W)
  have hsqm : Squarefree m := hsq.squarefree_of_dvd hdvd_m
  have hm6 : m.Coprime 6 := hcop6.coprime_dvd_left hdvd_m
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hsqm.ne_zero
  have hm_le : m ≤ X := le_trans (Nat.le_of_dvd (by omega) hdvd_m) hhi
  have hmW : m.Coprime W := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpW : p ∣ W := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hpn : p ∣ n := dvd_trans hpm hdvd_m
    have hpg : p ∣ Nat.gcd n W := Nat.dvd_gcd hpn hpW
    have hmul : Nat.gcd n W * m = n := by
      rw [← hm]; exact CommonFibre50.mul_div_eq_self (Nat.gcd_dvd_left n W)
    have hp2 : p * p ∣ n := by
      rw [← hmul]; exact Nat.mul_dvd_mul hpg hpm
    exact hp.not_isUnit (hsq p hp2)
  exact ⟨hsqm, hm6.mul_right hmW, hm_pos, hm_le⟩

theorem fibreW_empty_of_not_mem_coreSet {X W m : ℕ} (hm : m ∉ coreSet X W) :
    fibreW X W m = ∅ := by
  ext n
  simp only [Finset.notMem_empty, iff_false]
  intro hn
  obtain ⟨hsq, hcop, hpos, hle⟩ := mem_fibreW_props hn
  exact hm (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos, hle⟩, hsq, hcop⟩)

theorem H_W_eq_zero_of_not_mem_coreSet {X W m : ℕ} (hm : m ∉ coreSet X W) :
    H_W X W m = 0 := by
  unfold H_W
  rw [fibreW_empty_of_not_mem_coreSet hm, Finset.sum_empty]

theorem H_W_eq_mu_mul_S_W {X W m : ℕ} (hsqW : Squarefree W)
    (hsqm : Squarefree m) (hcop : m.Coprime (6 * W)) :
    H_W X W m = moebius m * S_W X W m := by
  unfold H_W S_W fibreW
  rw [Finset.mul_sum]
  have hWpos : 0 < W := Nat.pos_of_ne_zero hsqW.ne_zero
  have hm6 : m.Coprime 6 := hcop.coprime_dvd_right (dvd_mul_right 6 W)
  have hmW : m.Coprime W := hcop.coprime_dvd_right (dvd_mul_left W 6)
  apply Finset.sum_nbij (fun n => Nat.gcd n W)
  · intro n hn
    obtain ⟨hband, hdiv⟩ := mem_filter.mp hn
    obtain ⟨hIoc, _, hcop6⟩ := mem_filter.mp hband
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
    have hmul : Nat.gcd n W * m = n := by
      rw [← hdiv]; exact CommonFibre50.mul_div_eq_self (Nat.gcd_dvd_left n W)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n W, ne_of_gt hWpos⟩, ?_, ?_, ?_⟩
    · exact hcop6.coprime_dvd_left (Nat.gcd_dvd_left n W)
    · rw [hmul]; exact hlo
    · rw [hmul]; exact hhi
  · intro n1 hn1 n2 hn2 heq
    have h1 : Nat.gcd n1 W * m = n1 := by
      rw [← (mem_filter.mp hn1).2]; exact CommonFibre50.mul_div_eq_self (Nat.gcd_dvd_left n1 W)
    have h2 : Nat.gcd n2 W * m = n2 := by
      rw [← (mem_filter.mp hn2).2]; exact CommonFibre50.mul_div_eq_self (Nat.gcd_dvd_left n2 W)
    dsimp only at heq; rw [← h1, ← h2, heq]
  · intro a ha
    obtain ⟨hdivW, ha6, hlo, hhi⟩ := mem_filter.mp ha
    have haW : a ∣ W := (Nat.mem_divisors.mp hdivW).1
    have hsqa : Squarefree a := hsqW.squarefree_of_dvd haW
    have ham_cop : a.Coprime m := (hmW.coprime_dvd_right haW).symm
    have hsq_am : Squarefree (a * m) := (Nat.squarefree_mul ham_cop).mpr ⟨hsqa, hsqm⟩
    have hcop6_am : (a * m).Coprime 6 := ha6.mul_left hm6
    have hgcd_am : Nat.gcd (a * m) W = a := by
      have h1 : Nat.gcd (a * m) W = Nat.gcd a W := Nat.Coprime.gcd_mul_right_cancel a hmW
      rw [h1, Nat.gcd_eq_left haW]
    refine ⟨a * m, ?_, hgcd_am⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, hsq_am, hcop6_am⟩, ?_⟩
    rw [hgcd_am, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hsqa.ne_zero)]
  · intro n hn
    obtain ⟨_, hdiv⟩ := mem_filter.mp hn
    have hmul : Nat.gcd n W * m = n := by
      rw [← hdiv]; exact CommonFibre50.mul_div_eq_self (Nat.gcd_dvd_left n W)
    have hcop_gm : (Nat.gcd n W).Coprime m :=
      (hmW.coprime_dvd_right (Nat.gcd_dvd_right n W)).symm
    nth_rw 1 [← hmul]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_gm, mul_comm]

theorem V_band_eq_sum_H_W (X W : ℕ) :
    V_band X = ∑ m ∈ coreSet X W, H_W X W m := by
  unfold V_band H_W fibreW
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n / Nat.gcd n W) (t := coreSet X W)]
  intro n hn
  have hn' : n ∈ fibreW X W (n / Nat.gcd n W) := mem_filter.mpr ⟨hn, rfl⟩
  obtain ⟨hsq, hcop, hpos, hle⟩ := mem_fibreW_props hn'
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos, hle⟩, hsq, hcop⟩

theorem abs_V_band_le_A_mass (X W : ℕ) :
    |V_band X| ≤ A_mass X W := by
  rw [V_band_eq_sum_H_W X W]
  unfold A_mass
  exact Finset.abs_sum_le_sum_abs _ _

/-! ### 3. Exact fibre partition under adjoining a new prime `q` -/

lemma gcd_mul_prime_of_not_dvd {n W q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ n) :
    Nat.gcd n (W * q) = Nat.gcd n W := by
  have hcq : q.Coprime n := hq.coprime_iff_not_dvd.mpr hnd
  exact Nat.Coprime.gcd_mul_right_cancel_right W hcq

lemma gcd_mul_prime_of_dvd {n W q : ℕ} (hWq : W.Coprime q) (hd : q ∣ n) :
    Nat.gcd n (W * q) = Nat.gcd n W * q := by
  obtain ⟨k, rfl⟩ := hd
  have h1 : Nat.gcd (q * k) (W * q) = q * Nat.gcd k W := by
    rw [mul_comm W q, Nat.gcd_mul_left]
  have h2 : Nat.gcd (q * k) W = Nat.gcd k W := by
    rw [mul_comm q k]
    exact Nat.Coprime.gcd_mul_right_cancel k hWq.symm
  rw [h1, h2, mul_comm]

theorem fibreW_mul_prime_disjoint {X W q m : ℕ} (hmq : ¬ q ∣ m) :
    Disjoint (fibreW X W m) (fibreW X W (q * m)) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  have e1 : n / Nat.gcd n W = m := (mem_filter.mp h1).2
  have e2 : n / Nat.gcd n W = q * m := (mem_filter.mp h2).2
  rw [e1] at e2
  exact hmq (e2 ▸ dvd_mul_right q m)

theorem fibreW_mul_prime_union {X W q m : ℕ} (hq : q.Prime) (hWq : W.Coprime q) (hmq : ¬ q ∣ m) :
    fibreW X (W * q) m = fibreW X W m ∪ fibreW X W (q * m) := by
  ext n
  simp only [fibreW, mem_union, mem_filter]
  constructor
  · rintro ⟨hband, hdiv⟩
    have hsq : Squarefree n := (mem_filter.mp hband).2.1
    by_cases hqn : q ∣ n
    · right
      refine ⟨hband, ?_⟩
      have hg : Nat.gcd n (W * q) = Nat.gcd n W * q := gcd_mul_prime_of_dvd hWq hqn
      rw [hg] at hdiv
      have hmul : (Nat.gcd n W * q) * m = n := by
        rw [← hdiv]; exact CommonFibre50.mul_div_eq_self (hg ▸ Nat.gcd_dvd_left n (W * q))
      have hpos : 0 < Nat.gcd n W := Nat.gcd_pos_of_pos_left W (Nat.pos_of_ne_zero hsq.ne_zero)
      have hmul' : Nat.gcd n W * (q * m) = n := by linarith
      nth_rw 1 [← hmul']
      exact Nat.mul_div_cancel_left (q * m) hpos
    · left
      refine ⟨hband, ?_⟩
      rw [gcd_mul_prime_of_not_dvd hq hqn] at hdiv
      exact hdiv
  · rintro (⟨hband, hdiv⟩ | ⟨hband, hdiv⟩)
    · refine ⟨hband, ?_⟩
      have hqn : ¬ q ∣ n := by
        intro hd
        have hmul : Nat.gcd n W * m = n := by
          rw [← hdiv]; exact CommonFibre50.mul_div_eq_self (Nat.gcd_dvd_left n W)
        have hd' : q ∣ Nat.gcd n W * m := hmul.symm ▸ hd
        rcases hq.dvd_mul.mp hd' with hqg | hqm
        · have hqW : q ∣ W := dvd_trans hqg (Nat.gcd_dvd_right n W)
          exact hq.not_isUnit (Nat.isUnit_iff.mpr (Nat.dvd_one.mp (hWq.symm.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hqW)))
        · exact hmq hqm
      rw [gcd_mul_prime_of_not_dvd hq hqn, hdiv]
    · refine ⟨hband, ?_⟩
      have hsq : Squarefree n := (mem_filter.mp hband).2.1
      have hmul : Nat.gcd n W * (q * m) = n := by
        rw [← hdiv]; exact CommonFibre50.mul_div_eq_self (Nat.gcd_dvd_left n W)
      have hqn : q ∣ n := by
        rw [← hmul]; exact dvd_mul_of_dvd_right (dvd_mul_right q m) _
      have hg : Nat.gcd n (W * q) = Nat.gcd n W * q := gcd_mul_prime_of_dvd hWq hqn
      rw [hg]
      have hpos : 0 < Nat.gcd n W * q :=
        Nat.mul_pos (Nat.gcd_pos_of_pos_left W (Nat.pos_of_ne_zero hsq.ne_zero)) hq.pos
      have hmul' : (Nat.gcd n W * q) * m = n := by linarith
      nth_rw 1 [← hmul']
      exact Nat.mul_div_cancel_left m hpos

theorem H_W_mul_prime_add {X W q m : ℕ} (hq : q.Prime) (hWq : W.Coprime q) (hmq : ¬ q ∣ m) :
    H_W X (W * q) m = H_W X W m + H_W X W (q * m) := by
  unfold H_W
  rw [fibreW_mul_prime_union hq hWq hmq,
      Finset.sum_union (fibreW_mul_prime_disjoint hmq)]

/-! ### 4. Exact merge gain, nonnegativity, no double-use, and telescoping -/

theorem pairGain_eq_two_min (a b : ℤ) :
    pairGain a b = if a * b < 0 then 2 * min |a| |b| else 0 := by
  unfold pairGain
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hmul : ¬ a * b < 0 := not_lt.mpr (mul_nonneg ha hb)
    simp only [hmul, ↓reduceIte]
    rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
    ring
  · have hb' : b < 0 := lt_of_not_ge hb
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hmul : a * b < 0 := mul_neg_of_pos_of_neg ha_pos hb'
      simp only [hmul, ↓reduceIte]
      rw [abs_of_pos ha_pos, abs_of_neg hb']
      rcases le_or_gt a (-b) with hle | hgt
      · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right (le_of_lt hgt), abs_of_pos (by linarith)]; ring
  · have ha' : a < 0 := lt_of_not_ge ha
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hmul : a * b < 0 := mul_neg_of_neg_of_pos ha' hb_pos
      simp only [hmul, ↓reduceIte]
      rw [abs_of_neg ha', abs_of_pos hb_pos]
      rcases le_or_gt (-a) b with hle | hgt
      · rw [min_eq_left hle, abs_of_nonneg (by linarith)]; ring
      · rw [min_eq_right (le_of_lt hgt), abs_of_neg (by linarith)]; ring
  · have ha' : a < 0 := lt_of_not_ge ha
    have hb' : b < 0 := lt_of_not_ge hb
    have hmul : ¬ a * b < 0 := not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg ha' hb'))
    simp only [hmul, ↓reduceIte]
    rw [abs_of_neg ha', abs_of_neg hb', abs_of_neg (by linarith)]
    ring

theorem pairGain_nonneg (a b : ℤ) : 0 ≤ pairGain a b := by
  unfold pairGain
  linarith [abs_add_le a b]

theorem mergeGain_nonneg (X W q : ℕ) : 0 ≤ mergeGain X W q := by
  unfold mergeGain
  exact Finset.sum_nonneg (fun _ _ => pairGain_nonneg _ _)

theorem sum_coreSet_split (X W q : ℕ) (hq : q.Prime) (hqW : q.Coprime (6 * W))
    (f : ℕ → ℤ) (hzero : ∀ k, k ∉ coreSet X W → f k = 0) :
    ∑ k ∈ coreSet X W, f k = ∑ m ∈ coreSet X (W * q), (f m + f (q * m)) := by
  set S0 := (coreSet X W).filter (fun k => ¬ q ∣ k)
  set S1 := (coreSet X W).filter (fun k => q ∣ k)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1 h2
  have hunion : S0 ∪ S1 = coreSet X W := by
    ext k; simp only [S0, S1, mem_union, mem_filter]; tauto
  have hS0_eq : S0 = coreSet X (W * q) := by
    ext m
    simp only [S0, coreSet, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hIoc, hsq, hcop⟩, hnd⟩
      have hmq : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hnd).symm
      exact ⟨hIoc, hsq, by rw [← mul_assoc]; exact hcop.mul_right hmq⟩
    · rintro ⟨hIoc, hsq, hcop⟩
      have hcopW : m.Coprime (6 * W) := hcop.coprime_dvd_right (by rw [← mul_assoc]; exact dvd_mul_right (6 * W) q)
      have hmq : m.Coprime q := hcop.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left q W) 6)
      have hnd : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hmq.symm
      exact ⟨⟨hIoc, hsq, hcopW⟩, hnd⟩
  have hS1_eq : ∑ k ∈ S1, f k = ∑ m ∈ coreSet X (W * q), f (q * m) := by
    have hsub : ∑ k ∈ S1, f k = ∑ m ∈ (coreSet X (W * q)).filter (fun m => q * m ≤ X), f (q * m) := by
      apply Finset.sum_nbij (fun k => k / q)
      · intro k hk
        obtain ⟨hkC, hqk⟩ := mem_filter.mp hk
        obtain ⟨hIoc, hsqk, hcopk⟩ := mem_filter.mp hkC
        obtain ⟨_, hkle⟩ := mem_Ioc.mp hIoc
        have hmul : q * (k / q) = k := CommonFibre50.mul_div_eq_self hqk
        have hdvd_m : k / q ∣ k := Nat.div_dvd_of_dvd hqk
        have hsqm : Squarefree (k / q) := hsqk.squarefree_of_dvd hdvd_m
        have hcopW : (k / q).Coprime (6 * W) := hcopk.coprime_dvd_left hdvd_m
        have hqnm : ¬ q ∣ k / q := by
          intro hd
          have hqq : q * q ∣ k := by rw [← hmul]; exact Nat.mul_dvd_mul_left q hd
          exact hq.not_isUnit (hsqk q hqq)
        have hmq : (k / q).Coprime q := (hq.coprime_iff_not_dvd.mpr hqnm).symm
        have hmpos : 0 < k / q := Nat.pos_of_ne_zero hsqm.ne_zero
        have hmle : k / q ≤ X := le_trans (Nat.div_le_self k q) hkle
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hmpos, hmle⟩, hsqm, ?_⟩, ?_⟩
        · rw [← mul_assoc]; exact hcopW.mul_right hmq
        · rw [hmul]; exact hkle
      · intro k1 hk1 k2 hk2 heq
        have h1 : q * (k1 / q) = k1 := CommonFibre50.mul_div_eq_self (mem_filter.mp hk1).2
        have h2 : q * (k2 / q) = k2 := CommonFibre50.mul_div_eq_self (mem_filter.mp hk2).2
        dsimp only at heq; rw [← h1, ← h2, heq]
      · intro m hm
        obtain ⟨hmC, hqm_le⟩ := mem_filter.mp hm
        obtain ⟨hIoc, hsqm, hcopm⟩ := mem_filter.mp hmC
        obtain ⟨hmpos, _⟩ := mem_Ioc.mp hIoc
        have hcopW : m.Coprime (6 * W) := hcopm.coprime_dvd_right (by rw [← mul_assoc]; exact dvd_mul_right (6 * W) q)
        have hmq : m.Coprime q := hcopm.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left q W) 6)
        have hsq_qm : Squarefree (q * m) := (Nat.squarefree_mul hmq.symm).mpr ⟨hq.squarefree, hsqm⟩
        have hcop_qm : (q * m).Coprime (6 * W) := hqW.mul_left hcopW
        refine ⟨q * m, ?_, Nat.mul_div_cancel_left m hq.pos⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hq.pos hmpos, hqm_le⟩, hsq_qm, hcop_qm⟩, dvd_mul_right q m⟩
      · intro k hk
        rw [CommonFibre50.mul_div_eq_self (mem_filter.mp hk).2]
    rw [hsub]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hnot
    apply hzero (q * m)
    intro hmem
    have hle : q * m ≤ X := (mem_Ioc.mp (mem_filter.mp hmem).1).2
    exact hnot (mem_filter.mpr ⟨hm, hle⟩)
  rw [← hunion, Finset.sum_union hdisj, hS0_eq, hS1_eq, Finset.sum_add_distrib]

/-- Exact one-step L1 mass drop equals `mergeGain X W q`. -/
theorem A_mass_step_eq (X W q : ℕ) (hq : q.Prime) (hqW : q.Coprime (6 * W)) :
    A_mass X W - A_mass X (W * q) = mergeGain X W q := by
  have hWq : W.Coprime q := (hqW.coprime_dvd_right (dvd_mul_left W 6)).symm
  unfold A_mass mergeGain pairGain
  rw [sum_coreSet_split X W q hq hqW (fun k => |H_W X W k|)
      (fun k hk => by rw [H_W_eq_zero_of_not_mem_coreSet hk, abs_zero])]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hcopm : m.Coprime (6 * (W * q)) := (mem_filter.mp hm).2.2
  have hmq : m.Coprime q := hcopm.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left q W) 6)
  have hnd : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hmq.symm
  rw [H_W_mul_prime_add hq hWq hnd]

theorem A_mass_step_le (X W q : ℕ) (hq : q.Prime) (hqW : q.Coprime (6 * W)) :
    A_mass X (W * q) ≤ A_mass X W := by
  linarith [A_mass_step_eq X W q hq hqW, mergeGain_nonneg X W q]

/-- Recursive total merge gain along a list of primes adjoined to `W`. -/
def chainGain (X W : ℕ) : List ℕ → ℤ
  | [] => 0
  | q :: qs => mergeGain X W q + chainGain X (W * q) qs

/-- Exact telescoping of L1 mass over any list of distinct primes coprime to `6 * W`. -/
theorem A_mass_telescope (X : ℕ) :
    ∀ (qs : List ℕ) (W : ℕ),
      (∀ q ∈ qs, q.Prime) →
      qs.Nodup →
      (∀ q ∈ qs, q.Coprime (6 * W)) →
      A_mass X W - A_mass X (W * qs.prod) = chainGain X W qs
  | [], W, _, _, _ => by simp [chainGain]
  | q :: qs, W, hpr, hnd, hcop => by
    have hq : q.Prime := hpr q (by simp)
    have hqW : q.Coprime (6 * W) := hcop q (by simp)
    have hpr' : ∀ r ∈ qs, r.Prime := fun r hr => hpr r (by simp [hr])
    have hnd' : qs.Nodup := (List.nodup_cons.mp hnd).2
    have hq_not_in : q ∉ qs := (List.nodup_cons.mp hnd).1
    have hcop' : ∀ r ∈ qs, r.Coprime (6 * (W * q)) := by
      intro r hr
      have hrW : r.Coprime (6 * W) := hcop r (by simp [hr])
      have hrp : r.Prime := hpr' r hr
      have hrq : r.Coprime q := by
        rw [Nat.coprime_primes hrp hq]
        intro heq; subst heq; exact hq_not_in hr
      rw [← mul_assoc]
      exact hrW.mul_right hrq
    have hstep := A_mass_step_eq X W q hq hqW
    have hih := A_mass_telescope X qs (W * q) hpr' hnd' hcop'
    simp only [List.prod_cons, chainGain]
    rw [← mul_assoc]
    linarith

/-! ### 5. Order independence of final mass vs order dependence of step gains -/

theorem A_mass_comm (X W q1 q2 : ℕ) :
    A_mass X (W * q1 * q2) = A_mass X (W * q2 * q1) := by
  have heq : W * q1 * q2 = W * q2 * q1 := by ring
  rw [heq]

theorem two_step_gain_comm (X W q1 q2 : ℕ)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hne : q1 ≠ q2)
    (hc1 : q1.Coprime (6 * W)) (hc2 : q2.Coprime (6 * W)) :
    mergeGain X W q1 + mergeGain X (W * q1) q2 =
    mergeGain X W q2 + mergeGain X (W * q2) q1 := by
  have h12 : q1.Coprime q2 := (Nat.coprime_primes hq1 hq2).mpr hne
  have hc2' : q2.Coprime (6 * (W * q1)) := by
    rw [← mul_assoc]; exact hc2.mul_right h12.symm
  have hc1' : q1.Coprime (6 * (W * q2)) := by
    rw [← mul_assoc]; exact hc1.mul_right h12
  have e1 := A_mass_step_eq X W q1 hq1 hc1
  have e2 := A_mass_step_eq X (W * q1) q2 hq2 hc2'
  have e3 := A_mass_step_eq X W q2 hq2 hc2
  have e4 := A_mass_step_eq X (W * q2) q1 hq1 hc1'
  have hcomm := A_mass_comm X W q1 q2
  linarith

/-! ### 6. Negative singleton floor for primes beyond `X / 2` outside `6 * W` -/

theorem prime_fibreW_eq_neg_one {X W p : ℕ} (hsqW : Squarefree W) (hp : p.Prime)
    (hlo : X / 2 < p) (hhi : p ≤ X) (hcop : p.Coprime (6 * W)) :
    H_W X W p = -1 := by
  rw [H_W_eq_mu_mul_S_W hsqW hp.squarefree hcop]
  unfold S_W
  have hWpos : 0 < W := Nat.pos_of_ne_zero hsqW.ne_zero
  have hfil : W.divisors.filter (fun a => a.Coprime 6 ∧ X / 2 < a * p ∧ a * p ≤ X) = {1} := by
    ext a
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hdivW, _, h1, h2⟩
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdivW).1 hWpos
      by_contra hne1
      have ha2 : 2 ≤ a := by omega
      have : 2 * p ≤ a * p := Nat.mul_le_mul_right p ha2
      omega
    · rintro rfl
      exact ⟨Nat.one_mem_divisors.mpr (ne_of_gt hWpos), Nat.coprime_one_left 6, by simpa using hlo, by simpa using hhi⟩
  rw [hfil, Finset.sum_singleton, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_one, mul_one]

theorem A_mass_ge_prime_floor (X W : ℕ) (hsqW : Squarefree W) :
    ((P_out X W).card : ℤ) ≤ A_mass X W := by
  unfold A_mass
  have hsub : P_out X W ⊆ coreSet X W := by
    intro p hp
    obtain ⟨hIoc, hpr, hcop⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, hhi⟩, hpr.squarefree, hcop⟩
  calc ((P_out X W).card : ℤ)
      = ∑ p ∈ P_out X W, (1 : ℤ) := by simp
    _ = ∑ p ∈ P_out X W, |H_W X W p| := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hIoc, hpr, hcop⟩ := mem_filter.mp hp
        obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
        rw [prime_fibreW_eq_neg_one hsqW hpr hlo hhi hcop]; norm_num
    _ ≤ ∑ m ∈ coreSet X W, |H_W X W m| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)

/-! ### 7. Independent arithmetic lower bound on a proper subfamily (no principal window, no RH) -/

lemma moebius_mul_self_of_squarefree {m : ℕ} (hsqm : Squarefree m) :
    (moebius m : ℤ) * (moebius m : ℤ) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsqm]
  rw [← pow_two, ← pow_mul, mul_comm, pow_mul]
  norm_num

lemma abs_moebius_of_squarefree {m : ℕ} (hsqm : Squarefree m) :
    |(moebius m : ℤ)| = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsqm, abs_pow, abs_neg, abs_one, one_pow]

/-- Because `μ(m)^2 = 1` for squarefree `m` and `μ(q*m) = -μ(m)`, the sign test
    `H_W(m) * H_W(q*m)` is completely independent of `μ(m)`. -/
theorem sign_test_indep_of_mu {X W q m : ℕ} (hsqW : Squarefree W) (hq : q.Prime)
    (hqW : q.Coprime (6 * W)) (hsqm : Squarefree m) (hcop : m.Coprime (6 * (W * q))) :
    H_W X W m * H_W X W (q * m) = -(S_W X W m * S_W X W (q * m)) := by
  have hcopW : m.Coprime (6 * W) := hcop.coprime_dvd_right (by rw [← mul_assoc]; exact dvd_mul_right (6 * W) q)
  have hmq : m.Coprime q := hcop.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left q W) 6)
  have hsq_qm : Squarefree (q * m) := (Nat.squarefree_mul hmq.symm).mpr ⟨hq.squarefree, hsqm⟩
  have hcop_qm : (q * m).Coprime (6 * W) := hqW.mul_left hcopW
  rw [H_W_eq_mu_mul_S_W hsqW hsqm hcopW, H_W_eq_mu_mul_S_W hsqW hsq_qm hcop_qm]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmq.symm,
      ArithmeticFunction.moebius_apply_prime hq]
  have hmu2 := moebius_mul_self_of_squarefree hsqm
  calc (moebius m : ℤ) * S_W X W m * (-1 * moebius m * S_W X W (q * m))
      = -((moebius m : ℤ) * moebius m) * (S_W X W m * S_W X W (q * m)) := by ring
    _ = -(S_W X W m * S_W X W (q * m)) := by rw [hmu2]; ring

/-- Proper subfamily `S_A(X) = {m ∈ (X/58, X/35] : Squarefree m ∧ gcd(m, 6*35*29) = 1}`. -/
def subfamA (X : ℕ) : Finset ℕ :=
  (Ioc (X / 58) (X / 35)).filter (fun m => Squarefree m ∧ m.Coprime (6 * (35 * 29)))

lemma divisors_35 : (35 : ℕ).divisors = {1, 5, 7, 35} := by decide

lemma moebius_35 : moebius 35 = 1 := by
  have hcop : (5 : ℕ).Coprime 7 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  change moebius (5 * 7) = 1
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime h5,
      ArithmeticFunction.moebius_apply_prime h7]
  norm_num

/-- On every `m ∈ subfamA X`, `S_W X 35 m = 1` and `S_W X 35 (29 * m) = 1`,
    forcing `pairGain (H_W X 35 m) (H_W X 35 (29 * m)) = 2` unconditionally. -/
theorem subfamily_A_pairGain_eq_two {X m : ℕ} (hm : m ∈ subfamA X) :
    pairGain (H_W X 35 m) (H_W X 35 (29 * m)) = 2 := by
  obtain ⟨hIoc, hsqm, hcop⟩ := mem_filter.mp hm
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
  have hsq35 : Squarefree 35 := by
    have hcop57 : (5 : ℕ).Coprime 7 := by decide
    exact (Nat.squarefree_mul hcop57).mpr ⟨(by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 7).squarefree⟩
  have h29p : Nat.Prime 29 := by decide
  have h29c : (29 : ℕ).Coprime (6 * 35) := by decide
  have hcop35 : m.Coprime (6 * 35) := hcop.coprime_dvd_right (by decide : 6 * 35 ∣ 6 * (35 * 29))
  have hm29 : m.Coprime 29 := hcop.coprime_dvd_right (by decide : 29 ∣ 6 * (35 * 29))
  have hsq_29m : Squarefree (29 * m) := (Nat.squarefree_mul hm29.symm).mpr ⟨h29p.squarefree, hsqm⟩
  have hcop_29m : (29 * m).Coprime (6 * 35) := h29c.mul_left hcop35
  have hSW1 : S_W X 35 m = 1 := by
    unfold S_W
    rw [divisors_35]
    have hfil : ({1, 5, 7, 35} : Finset ℕ).filter (fun a => a.Coprime 6 ∧ X / 2 < a * m ∧ a * m ≤ X) = {35} := by
      ext a
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, _, h1, h2⟩ <;> omega
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inr rfl)), by decide, by omega, by omega⟩
    rw [hfil, Finset.sum_singleton, moebius_35]
  have hSW2 : S_W X 35 (29 * m) = 1 := by
    unfold S_W
    rw [divisors_35]
    have hfil : ({1, 5, 7, 35} : Finset ℕ).filter (fun a => a.Coprime 6 ∧ X / 2 < a * (29 * m) ∧ a * (29 * m) ≤ X) = {1} := by
      ext a
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, _, h1, h2⟩ <;> omega
      · rintro rfl
        exact ⟨Or.inl rfl, by decide, by omega, by omega⟩
    rw [hfil, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
  rw [H_W_eq_mu_mul_S_W hsq35 hsqm hcop35, H_W_eq_mu_mul_S_W hsq35 hsq_29m hcop_29m, hSW1, hSW2]
  rw [mul_one, mul_one,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hm29.symm,
      ArithmeticFunction.moebius_apply_prime h29p]
  unfold pairGain
  have habs := abs_moebius_of_squarefree hsqm
  have hzero : (moebius m : ℤ) + (-1 : ℤ) * moebius m = 0 := by ring
  rw [hzero, abs_zero, abs_mul, abs_neg, abs_one, one_mul, habs]
  norm_num

/-- Unconditional arithmetic lower bound on `mergeGain X 35 29` for ALL `X : ℕ`,
    using only public support and cofactor structure (no principal window, no RH). -/
theorem mergeGain_35_29_ge_two_subfamA (X : ℕ) :
    2 * ((subfamA X).card : ℤ) ≤ mergeGain X 35 29 := by
  unfold mergeGain
  have hsub : subfamA X ⊆ coreSet X (35 * 29) := by
    intro m hm
    obtain ⟨hIoc, hsq, hcop⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hsq, hcop⟩
  calc 2 * ((subfamA X).card : ℤ)
      = ∑ m ∈ subfamA X, (2 : ℤ) := by simp [mul_comm]
    _ = ∑ m ∈ subfamA X, pairGain (H_W X 35 m) (H_W X 35 (29 * m)) := by
        apply Finset.sum_congr rfl
        intro m hm
        exact (subfamily_A_pairGain_eq_two hm).symm
    _ ≤ ∑ m ∈ coreSet X (35 * 29), pairGain (H_W X 35 m) (H_W X 35 (29 * m)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pairGain_nonneg _ _)

/-- Concrete order-dependence witness: at `X = 57, W = 35`, adjoining `q = 29` gives
    `mergeGain 57 35 29 ≥ 2` (since `1 ∈ subfamA 57`), whereas adjoining `q = 11` gives
    `mergeGain 57 35 11 = 0`. -/
theorem step_gain_order_dependent_57 :
    mergeGain 57 35 11 = 0 ∧ 2 ≤ mergeGain 57 35 29 := by
  constructor
  · unfold mergeGain
    apply Finset.sum_eq_zero
    intro m hm
    obtain ⟨hIoc, hsqm, hcop⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
    have hsq35 : Squarefree 35 :=
      (Nat.squarefree_mul (by decide : (5 : ℕ).Coprime 7)).mpr
        ⟨(by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 7).squarefree⟩
    by_cases hm1 : m = 1
    · subst hm1
      have h1 : H_W 57 35 1 = 1 := by
        rw [H_W_eq_mu_mul_S_W hsq35 squarefree_one (by decide : (1 : ℕ).Coprime (6 * 35)),
            ArithmeticFunction.moebius_apply_one, one_mul]
        unfold S_W; rw [divisors_35]
        have hf : ({1, 5, 7, 35} : Finset ℕ).filter (fun a => a.Coprime 6 ∧ 57 / 2 < a * 1 ∧ a * 1 ≤ 57) = {35} := by
          ext a; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, _, h1, h2⟩ <;> omega
          · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), by decide, by omega, by omega⟩
        rw [hf, Finset.sum_singleton, moebius_35]
      have h11 : H_W 57 35 (11 * 1) = 1 := by
        rw [mul_one, H_W_eq_mu_mul_S_W hsq35 (by decide : Nat.Prime 11).squarefree (by decide : (11 : ℕ).Coprime (6 * 35)),
            ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 11)]
        unfold S_W; rw [divisors_35]
        have hf : ({1, 5, 7, 35} : Finset ℕ).filter (fun a => a.Coprime 6 ∧ 57 / 2 < a * 11 ∧ a * 11 ≤ 57) = {5} := by
          ext a; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, _, h1, h2⟩ <;> omega
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by decide, by omega, by omega⟩
        rw [hf, Finset.sum_singleton, ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)]
        norm_num
      rw [h1, h11]; unfold pairGain; norm_num
    · have hgt : 57 < 11 * m := by
        by_cases h6 : m ≤ 5
        · have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hcop (by decide)
        · omega
      have hnot : 11 * m ∉ coreSet 57 35 := by
        intro hmem; have := (mem_Ioc.mp (mem_filter.mp hmem).1).2; omega
      rw [H_W_eq_zero_of_not_mem_coreSet hnot]
      unfold pairGain; simp
  · have h1 : (1 : ℕ) ∈ subfamA 57 := by
      unfold subfamA
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, squarefree_one, by decide⟩
    have hcard : 1 ≤ (subfamA 57).card := Finset.one_le_card.mpr ⟨1, h1⟩
    have hbd := mergeGain_35_29_ge_two_subfamA 57
    omega

end
end WheelRefine51
