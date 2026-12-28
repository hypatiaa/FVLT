import SurvivorBridge
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial

open Finset ArithmeticFunction SurvivorBridge
open scoped Classical

namespace CommonFibre50

noncomputable section

def band (X : ℕ) : Finset ℕ :=
  (Ioc (X / 2) X).filter (fun n => Squarefree n ∧ n.Coprime 6)

def fibreSum (X y m : ℕ) : ℤ :=
  ∑ n ∈ (band X).filter (fun n => n / Nat.gcd n (Nat.factorial y) = m), moebius n

def wheelFibreSum (X y m : ℕ) : ℤ :=
  ∑ n ∈ (band X).filter (fun n => n / Nat.gcd n (wheel y) = m), moebius n

def Hm (X y m : ℕ) : ℤ :=
  moebius m * ∑ a ∈ (wheel y).divisors.filter (fun a => a.Coprime 6 ∧ X / 2 < a * m ∧ a * m ≤ X), moebius a

theorem fibreSum_eq_wheel (X y m : ℕ) : fibreSum X y m = wheelFibreSum X y m := by
  unfold fibreSum wheelFibreSum
  congr 1
  ext n
  simp only [mem_filter]
  constructor <;> rintro ⟨hn, heq⟩
  · have hsq : Squarefree n := (mem_filter.mp hn).2.1
    rw [SurvivorBridge.commonLabel hsq y] at heq
    exact ⟨hn, heq⟩
  · have hsq : Squarefree n := (mem_filter.mp hn).2.1
    rw [← SurvivorBridge.commonLabel hsq y] at heq
    exact ⟨hn, heq⟩

lemma wheel_pos (y : ℕ) : 0 < wheel y := by
  unfold wheel
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma wheel_squarefree (y : ℕ) : Squarefree (wheel y) := by
  unfold wheel
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have h1 : p ∣ ∏ q ∈ (Nat.factorial y).primeFactors, q := dvd_trans (dvd_mul_left p p) hdvd
  obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.exists_mem_finset_dvd h1
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hq_dvd
  subst hpq
  have hsplit : ∏ r ∈ (Nat.factorial y).primeFactors, r = p * ∏ r ∈ (Nat.factorial y).primeFactors.erase p, r :=
    (Finset.mul_prod_erase _ _ hq_mem).symm
  rw [hsplit] at hdvd
  have h2 : p ∣ ∏ r ∈ (Nat.factorial y).primeFactors.erase p, r :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
  obtain ⟨r, hr_mem, hr_dvd⟩ := hp.prime.exists_mem_finset_dvd h2
  have hr_ne : r ≠ p := ne_of_mem_erase hr_mem
  have hr_pr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr_mem)
  exact hr_ne ((Nat.prime_dvd_prime_iff_eq hp hr_pr).mp hr_dvd).symm

lemma mul_div_eq_self {a b : ℕ} (h : a ∣ b) : a * (b / a) = b := by
  obtain ⟨k, rfl⟩ := h
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero ha)]

lemma mem_wheelFibre_props {X y m n : ℕ}
    (hn : n ∈ (band X).filter (fun n => n / Nat.gcd n (wheel y) = m)) :
    Squarefree m ∧ m.Coprime (6 * wheel y) := by
  obtain ⟨hband, hm⟩ := mem_filter.mp hn
  obtain ⟨_, hsq, hcop6⟩ := mem_filter.mp hband
  have hdvd_m : m ∣ n := by
    rw [← hm]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n (wheel y))
  have hsqm : Squarefree m := hsq.squarefree_of_dvd hdvd_m
  have hm6 : m.Coprime 6 := hcop6.coprime_dvd_left hdvd_m
  have hmW : m.Coprime (wheel y) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpW : p ∣ wheel y := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hpn : p ∣ n := dvd_trans hpm hdvd_m
    have hpg : p ∣ Nat.gcd n (wheel y) := Nat.dvd_gcd hpn hpW
    have hmul : Nat.gcd n (wheel y) * m = n := by
      rw [← hm]; exact mul_div_eq_self (Nat.gcd_dvd_left n (wheel y))
    have hp2 : p * p ∣ n := by
      rw [← hmul]; exact Nat.mul_dvd_mul hpg hpm
    exact hp.not_isUnit (hsq p hp2)
  exact ⟨hsqm, hm6.mul_right hmW⟩

theorem fibre_zero_of_not_squarefree (X y m : ℕ) (hnsq : ¬ Squarefree m) :
    fibreSum X y m = 0 := by
  rw [fibreSum_eq_wheel]
  unfold wheelFibreSum
  have hemp : (band X).filter (fun n => n / Nat.gcd n (wheel y) = m) = ∅ := by
    ext n; simp only [Finset.notMem_empty, iff_false]
    intro hn; exact hnsq (mem_wheelFibre_props hn).1
  rw [hemp, Finset.sum_empty]

theorem fibre_zero_of_not_coprime (X y m : ℕ) (hncop : ¬ m.Coprime (6 * wheel y)) :
    fibreSum X y m = 0 := by
  rw [fibreSum_eq_wheel]
  unfold wheelFibreSum
  have hemp : (band X).filter (fun n => n / Nat.gcd n (wheel y) = m) = ∅ := by
    ext n; simp only [Finset.notMem_empty, iff_false]
    intro hn; exact hncop (mem_wheelFibre_props hn).2
  rw [hemp, Finset.sum_empty]

theorem fibreSum_eq_Hm {X y m : ℕ} (hsqm : Squarefree m) (hcop : m.Coprime (6 * wheel y)) :
    fibreSum X y m = Hm X y m := by
  rw [fibreSum_eq_wheel]
  unfold wheelFibreSum Hm
  rw [Finset.mul_sum]
  have hm6 : m.Coprime 6 := hcop.coprime_dvd_right (dvd_mul_right 6 (wheel y))
  have hmW : m.Coprime (wheel y) := hcop.coprime_dvd_right (dvd_mul_left (wheel y) 6)
  apply Finset.sum_nbij (fun n => Nat.gcd n (wheel y))
  · intro n hn
    obtain ⟨hband, hdiv⟩ := mem_filter.mp hn
    obtain ⟨hIoc, _, hcop6⟩ := mem_filter.mp hband
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
    have hmul : Nat.gcd n (wheel y) * m = n := by
      rw [← hdiv]; exact mul_div_eq_self (Nat.gcd_dvd_left n (wheel y))
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n (wheel y), ne_of_gt (wheel_pos y)⟩, ?_, ?_, ?_⟩
    · exact hcop6.coprime_dvd_left (Nat.gcd_dvd_left n (wheel y))
    · rw [hmul]; exact hlo
    · rw [hmul]; exact hhi
  · intro n1 hn1 n2 hn2 heq
    have h1 : Nat.gcd n1 (wheel y) * m = n1 := by
      rw [← (mem_filter.mp hn1).2]; exact mul_div_eq_self (Nat.gcd_dvd_left n1 (wheel y))
    have h2 : Nat.gcd n2 (wheel y) * m = n2 := by
      rw [← (mem_filter.mp hn2).2]; exact mul_div_eq_self (Nat.gcd_dvd_left n2 (wheel y))
    dsimp only at heq; rw [← h1, ← h2, heq]
  · intro a ha
    obtain ⟨hdivW, ha6, hlo, hhi⟩ := mem_filter.mp ha
    have haW : a ∣ wheel y := (Nat.mem_divisors.mp hdivW).1
    have hsqa : Squarefree a := (wheel_squarefree y).squarefree_of_dvd haW
    have ham_cop : a.Coprime m := (hmW.coprime_dvd_right haW).symm
    have hsq_am : Squarefree (a * m) := (Nat.squarefree_mul ham_cop).mpr ⟨hsqa, hsqm⟩
    have hcop6_am : (a * m).Coprime 6 := ha6.mul_left hm6
    have hgcd_am : Nat.gcd (a * m) (wheel y) = a := by
      have h1 : Nat.gcd (a * m) (wheel y) = Nat.gcd a (wheel y) :=
        Nat.Coprime.gcd_mul_right_cancel a hmW
      rw [h1, Nat.gcd_eq_left haW]
    refine ⟨a * m, ?_, hgcd_am⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, hsq_am, hcop6_am⟩, ?_⟩
    rw [hgcd_am, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hsqa.ne_zero)]
  · intro n hn
    obtain ⟨_, hdiv⟩ := mem_filter.mp hn
    have hmul : Nat.gcd n (wheel y) * m = n := by
      rw [← hdiv]; exact mul_div_eq_self (Nat.gcd_dvd_left n (wheel y))
    have hcop_gm : (Nat.gcd n (wheel y)).Coprime m :=
      (hmW.coprime_dvd_right (Nat.gcd_dvd_right n (wheel y))).symm
    nth_rw 1 [← hmul]; rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_gm, mul_comm]

theorem prime_fibre_eq_neg_one {X y p : ℕ} (hp : p.Prime)
    (hpy : y < p) (hlo : X / 2 < p) (hhi : p ≤ X) (hc6 : p.Coprime 6) :
    fibreSum X y p = -1 := by
  have hpW : p.Coprime (wheel y) := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.exists_mem_finset_dvd hdvd
    have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hq_dvd
    have hq_le : q ≤ y := (Nat.Prime.dvd_factorial hq_pr).mp (Nat.dvd_of_mem_primeFactors hq_mem)
    omega
  rw [fibreSum_eq_Hm hp.squarefree (hc6.mul_right hpW)]
  unfold Hm
  have hfil : (wheel y).divisors.filter (fun a => a.Coprime 6 ∧ X / 2 < a * p ∧ a * p ≤ X) = {1} := by
    ext a
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hdivW, _, h1, h2⟩
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdivW).1 (wheel_pos y)
      by_contra hne1
      have ha2 : 2 ≤ a := by omega
      have : 2 * p ≤ a * p := Nat.mul_le_mul_right p ha2
      omega
    · rintro rfl
      exact ⟨Nat.one_mem_divisors.mpr (ne_of_gt (wheel_pos y)), Nat.coprime_one_left 6, by simpa using hlo, by simpa using hhi⟩
  rw [hfil, Finset.sum_singleton, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_one, mul_one]

theorem within_fibre_cancel_invariance {F : Finset ℕ} {w : ℕ → ℤ} {n n1 : ℕ}
    (hn : n ∈ F) (hn1 : n1 ∈ F) (hne : n ≠ n1) (hopp : w n + w n1 = 0) :
    ∑ x ∈ F, w x = ∑ x ∈ (F.erase n).erase n1, w x := by
  have h1 : n1 ∈ F.erase n := mem_erase.mpr ⟨hne.symm, hn1⟩
  have hsum1 := Finset.add_sum_erase F w hn
  have hsum2 := Finset.add_sum_erase (F.erase n) w h1
  linarith

theorem cross_fibre_q_bound (M : Finset ℕ) (H : ℕ → ℤ) (q : ℕ) (hq : 0 < q)
    (hsqM : ∀ m ∈ M, ¬ q * q ∣ m)
    (hclosed : ∀ m ∈ M, ¬ q ∣ m → q * m ∉ M → H (q * m) = 0) :
    |∑ m ∈ M, H m| ≤
      ∑ m ∈ M.filter (fun m => ¬ q ∣ m), |H m + H (q * m)| +
      ∑ m ∈ M.filter (fun m => q ∣ m ∧ m / q ∉ M), |H m| := by
  set M0 := M.filter (fun m => ¬ q ∣ m)
  set M1_in := M.filter (fun m => q ∣ m ∧ m / q ∈ M)
  set M1_out := M.filter (fun m => q ∣ m ∧ m / q ∉ M)
  have hd1 : Disjoint M0 M1_in := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1 h2.1
  have hd2 : Disjoint (M0 ∪ M1_in) M1_out := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [M0, M1_in, M1_out, mem_union, mem_filter] at h1 h2
    rcases h1 with ⟨_, hnd⟩ | ⟨_, _, hin⟩
    · exact hnd h2.2.1
    · exact h2.2.2 hin
  have hun : M0 ∪ M1_in ∪ M1_out = M := by
    ext m; simp only [M0, M1_in, M1_out, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hd : q ∣ m
      · by_cases hin : m / q ∈ M
        · exact Or.inl (Or.inr ⟨h, hd, hin⟩)
        · exact Or.inr ⟨h, hd, hin⟩
      · exact Or.inl (Or.inl ⟨h, hd⟩)
  have hsum_part : ∑ m ∈ M, H m = ∑ m ∈ M0, H m + ∑ m ∈ M1_in, H m + ∑ m ∈ M1_out, H m := by
    rw [← hun, Finset.sum_union hd2, Finset.sum_union hd1]
  have hM1_eq : ∑ m ∈ M1_in, H m = ∑ m ∈ M0, H (q * m) := by
    have hsub : ∑ m ∈ M1_in, H m = ∑ m ∈ M0.filter (fun m => q * m ∈ M), H (q * m) := by
      apply Finset.sum_nbij (fun m => m / q)
      · intro m hm
        obtain ⟨hmM, hqm, hdivM⟩ := mem_filter.mp hm
        have hmul : q * (m / q) = m := mul_div_eq_self hqm
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hdivM, ?_⟩, by rw [hmul]; exact hmM⟩
        intro hqdiv
        have hqq : q * q ∣ m := by rw [← hmul]; exact Nat.mul_dvd_mul_left q hqdiv
        exact hsqM m hmM hqq
      · intro m1 hm1 m2 hm2 heq
        have h1 : q * (m1 / q) = m1 := mul_div_eq_self (mem_filter.mp hm1).2.1
        have h2 : q * (m2 / q) = m2 := mul_div_eq_self (mem_filter.mp hm2).2.1
        dsimp only at heq; rw [← h1, ← h2, heq]
      · intro k hk
        obtain ⟨hk0, hqkM⟩ := mem_filter.mp hk
        obtain ⟨hkM, _⟩ := mem_filter.mp hk0
        refine ⟨q * k, ?_, Nat.mul_div_cancel_left k hq⟩
        exact mem_filter.mpr ⟨hqkM, dvd_mul_right q k, by rw [Nat.mul_div_cancel_left k hq]; exact hkM⟩
      · intro m hm
        rw [mul_div_eq_self (mem_filter.mp hm).2.1]
    rw [hsub]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hnot
    have hmM : m ∈ M := (mem_filter.mp hm).1
    have hnd : ¬ q ∣ m := (mem_filter.mp hm).2
    have hqm_not : q * m ∉ M := fun h => hnot (mem_filter.mpr ⟨hm, h⟩)
    exact hclosed m hmM hnd hqm_not
  rw [hsum_part, hM1_eq, ← Finset.sum_add_distrib]
  calc |∑ m ∈ M0, (H m + H (q * m)) + ∑ m ∈ M1_out, H m|
      ≤ |∑ m ∈ M0, (H m + H (q * m))| + |∑ m ∈ M1_out, H m| := abs_add_le _ _
    _ ≤ ∑ m ∈ M0, |H m + H (q * m)| + ∑ m ∈ M1_out, |H m| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)

end
end CommonFibre50
