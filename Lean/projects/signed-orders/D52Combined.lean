import SurvivorBridge
import CommonFibre50
import WheelRefine51
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset ArithmeticFunction SurvivorBridge CommonFibre50 WheelRefine51
open scoped Classical

namespace D52Combined

noncomputable section

/-! ### Part A: Growing wheels, prime singleton floor for y <= X/2, and rough vs complementary cores -/

/-- Primes in `(X/2, X]` coprime to 6 (independent of wheel). -/
def P_band (X : ℕ) : Finset ℕ :=
  (Ioc (X / 2) X).filter (fun p => p.Prime ∧ p.Coprime 6)

/-- Rough cores `m > X/2` in `coreSet X W` (retaining squarefreeness and coprimality to `6 * W`). -/
def roughCores (X W : ℕ) : Finset ℕ :=
  (coreSet X W).filter (fun m => X / 2 < m)

/-- Complementary cores `m ≤ X/2` in `coreSet X W`. -/
def compCores (X W : ℕ) : Finset ℕ :=
  (coreSet X W).filter (fun m => m ≤ X / 2)

lemma prime_coprime_wheel_of_gt {p y : ℕ} (hp : p.Prime) (hpy : y < p) :
    p.Coprime (wheel y) := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.exists_mem_finset_dvd hdvd
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hq_dvd
  have hq_le : q ≤ y := (Nat.Prime.dvd_factorial hq_pr).mp (Nat.dvd_of_mem_primeFactors hq_mem)
  omega

/-- For any wheel cutoff `y ≤ X/2`, every prime `p ∈ (X/2, X]` coprime to 6 satisfies `H_W X (wheel y) p = -1`. -/
theorem prime_singleton_floor_wheel_le_half {X y p : ℕ} (hy : y ≤ X / 2)
    (hp : p ∈ P_band X) :
    H_W X (wheel y) p = -1 := by
  obtain ⟨hIoc, hpr, hc6⟩ := mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
  have hpy : y < p := by omega
  have hpW : p.Coprime (wheel y) := prime_coprime_wheel_of_gt hpr hpy
  exact prime_fibreW_eq_neg_one (wheel_squarefree y) hpr hlo hhi (hc6.mul_right hpW)

/-- For any `y ≤ X/2`, the total L1 fibre mass `A_mass X (wheel y)` is at least `|P_band X|`. -/
theorem A_mass_ge_P_band_of_le_half {X y : ℕ} (hy : y ≤ X / 2) :
    ((P_band X).card : ℤ) ≤ A_mass X (wheel y) := by
  have hsub : P_band X ⊆ P_out X (wheel y) := by
    intro p hp
    obtain ⟨hIoc, hpr, hc6⟩ := mem_filter.mp hp
    obtain ⟨hlo, _⟩ := mem_Ioc.mp hIoc
    exact mem_filter.mpr ⟨hIoc, hpr, hc6.mul_right (prime_coprime_wheel_of_gt hpr (by omega))⟩
  have hcard : ((P_band X).card : ℤ) ≤ ((P_out X (wheel y)).card : ℤ) :=
    Int.ofNat_le.mpr (Finset.card_le_card hsub)
  exact le_trans hcard (A_mass_ge_prime_floor X (wheel y) (wheel_squarefree y))

/-- Exact split of `V_band X` into rough cores `m > X/2` and complementary cores `m ≤ X/2`. -/
theorem V_band_split_rough_comp (X W : ℕ) :
    V_band X = ∑ m ∈ roughCores X W, H_W X W m + ∑ m ∈ compCores X W, H_W X W m := by
  rw [V_band_eq_sum_H_W X W]
  have hdisj : Disjoint (roughCores X W) (compCores X W) := by
    unfold roughCores compCores
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  have hunion : roughCores X W ∪ compCores X W = coreSet X W := by
    ext m; simp only [roughCores, compCores, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_ge (X / 2) m with hlt | hle
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hle⟩
  rw [← hunion, Finset.sum_union hdisj]

/-- Exact split of `A_mass X W` into rough and complementary core masses. -/
theorem A_mass_split_rough_comp (X W : ℕ) :
    A_mass X W = ∑ m ∈ roughCores X W, |H_W X W m| + ∑ m ∈ compCores X W, |H_W X W m| := by
  unfold A_mass
  have hdisj : Disjoint (roughCores X W) (compCores X W) := by
    unfold roughCores compCores
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  have hunion : roughCores X W ∪ compCores X W = coreSet X W := by
    ext m; simp only [roughCores, compCores, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_ge (X / 2) m with hlt | hle
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hle⟩
  rw [← hunion, Finset.sum_union hdisj]

/-- Every rough core `m > X/2` has singleton fibre `{m}`: within-core matching has zero pairs. -/
theorem roughCore_fibre_eq_singleton {X W m : ℕ} (hm : m ∈ roughCores X W) :
    fibreW X W m = {m} := by
  obtain ⟨hmC, hgt⟩ := mem_filter.mp hm
  obtain ⟨hIoc, hsqm, hcop⟩ := mem_filter.mp hmC
  obtain ⟨_, hle⟩ := mem_Ioc.mp hIoc
  have hm6 : m.Coprime 6 := hcop.coprime_dvd_right (dvd_mul_right 6 W)
  have hmW : m.Coprime W := hcop.coprime_dvd_right (dvd_mul_left W 6)
  ext n
  simp only [fibreW, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hband, hdiv⟩
    obtain ⟨hIocn, hsqn, _⟩ := mem_filter.mp hband
    obtain ⟨_, hlen⟩ := mem_Ioc.mp hIocn
    have hmul : Nat.gcd n W * m = n := by
      rw [← hdiv]; exact CommonFibre50.mul_div_eq_self (Nat.gcd_dvd_left n W)
    have hgpos : 0 < Nat.gcd n W := Nat.gcd_pos_of_pos_left W (Nat.pos_of_ne_zero hsqn.ne_zero)
    have hg1 : Nat.gcd n W = 1 := by
      by_contra hne
      have hg2 : 2 ≤ Nat.gcd n W := by omega
      have : 2 * m ≤ Nat.gcd n W * m := Nat.mul_le_mul_right m hg2
      omega
    rw [hg1, one_mul] at hmul
    exact hmul.symm
  · rintro rfl
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, hle⟩, hsqm, hm6⟩, ?_⟩
    rw [hmW.gcd_eq_one, Nat.div_one]

/-- No two distinct elements exist in any rough-core fibre (within-core matching is vacuous). -/
theorem within_core_vacuous_on_rough {X W m n1 n2 : ℕ} (hm : m ∈ roughCores X W)
    (h1 : n1 ∈ fibreW X W m) (h2 : n2 ∈ fibreW X W m) : n1 = n2 := by
  rw [roughCore_fibre_eq_singleton hm] at h1 h2
  rw [mem_singleton.mp h1, mem_singleton.mp h2]

theorem roughCore_H_W_eq_moebius {X W m : ℕ} (hm : m ∈ roughCores X W) :
    H_W X W m = moebius m := by
  unfold H_W
  rw [roughCore_fibre_eq_singleton hm, Finset.sum_singleton]

theorem A_rough_eq_card (X W : ℕ) :
    ∑ m ∈ roughCores X W, |H_W X W m| = ((roughCores X W).card : ℤ) := by
  calc ∑ m ∈ roughCores X W, |H_W X W m|
      = ∑ m ∈ roughCores X W, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hsqm : Squarefree m := (mem_filter.mp (mem_filter.mp hm).1).2.1
        rw [roughCore_H_W_eq_moebius hm, abs_moebius_of_squarefree hsqm]
    _ = ((roughCores X W).card : ℤ) := by simp

/-- At `y = Nat.sqrt X` (`θ = 1/2`), every rough core `m > X/2` (for `X ≥ 4`) is prime,
    so `H_W X (wheel (Nat.sqrt X)) m = -1` for every rough core (zero positive rough cores). -/
theorem roughCore_is_prime_at_sqrt {X m : ℕ} (hX : 4 ≤ X)
    (hm : m ∈ roughCores X (wheel (Nat.sqrt X))) : m.Prime := by
  obtain ⟨hmC, hgt⟩ := mem_filter.mp hm
  obtain ⟨hIoc, _, hcop⟩ := mem_filter.mp hmC
  obtain ⟨_, hle⟩ := mem_Ioc.mp hIoc
  have hne1 : m ≠ 1 := by omega
  have hmin_pr : m.minFac.Prime := Nat.minFac_prime hne1
  have hmin_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  by_contra hnp
  have hsq_le : m.minFac * m.minFac ≤ m := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hle_sqrt : m.minFac ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]; exact le_trans hsq_le hle
  have hdvd_fac : m.minFac ∣ Nat.factorial (Nat.sqrt X) :=
    hmin_pr.dvd_factorial.mpr hle_sqrt
  have hmem_pf : m.minFac ∈ (Nat.factorial (Nat.sqrt X)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmin_pr, hdvd_fac, (Nat.factorial_pos _).ne'⟩
  have hdvd_W : m.minFac ∣ wheel (Nat.sqrt X) :=
    Finset.dvd_prod_of_mem _ hmem_pf
  have hmW : m.Coprime (wheel (Nat.sqrt X)) := hcop.coprime_dvd_right (dvd_mul_left _ 6)
  have h1 : m.minFac ∣ 1 := hmW.gcd_eq_one ▸ Nat.dvd_gcd hmin_dvd hdvd_W
  exact hmin_pr.not_isUnit (Nat.isUnit_iff.mpr (Nat.dvd_one.mp h1))

theorem roughCore_eq_neg_one_at_sqrt {X m : ℕ} (hX : 4 ≤ X)
    (hm : m ∈ roughCores X (wheel (Nat.sqrt X))) :
    H_W X (wheel (Nat.sqrt X)) m = -1 := by
  rw [roughCore_H_W_eq_moebius hm,
      ArithmeticFunction.moebius_apply_prime (roughCore_is_prime_at_sqrt hX hm)]

/-- Any cross-core pairing restricted to `compCores X W` leaves at least `(roughCores X W).card`
    uncancelled mass. -/
theorem comp_only_pairing_leaves_rough_floor (X W : ℕ) (gain_comp : ℤ)
    (hgain : gain_comp ≤ ∑ m ∈ compCores X W, |H_W X W m|) :
    ((roughCores X W).card : ℤ) ≤ A_mass X W - gain_comp := by
  rw [A_mass_split_rough_comp X W, A_rough_eq_card X W]
  linarith

/-! ### Part B: Positive-part Cauchy-Schwarz lower bound under B >= 2A (without inferring net sign) -/

/-- Standard integer Cauchy-Schwarz: `(∑_{i ∈ I} f i)^2 ≤ |I| * ∑_{i ∈ I} (f i)^2`. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (I : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ I, f i) ^ 2 ≤ (I.card : ℤ) * ∑ i ∈ I, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand : ∑ i ∈ I, ∑ j ∈ I, (f i - f j) ^ 2 =
      2 * ((I.card : ℤ) * ∑ i ∈ I, (f i) ^ 2 - (∑ i ∈ I, f i) ^ 2) := by
    have h1 : ∀ i ∈ I, ∑ j ∈ I, (f i - f j) ^ 2 =
        (I.card : ℤ) * (f i) ^ 2 - 2 * f i * ∑ j ∈ I, f j + ∑ j ∈ I, (f j) ^ 2 := by
      intro i _
      have hsq : ∀ j ∈ I, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : ∑ i ∈ I, (2 * f i * ∑ j ∈ I, f j) = 2 * (∑ i ∈ I, f i) * (∑ j ∈ I, f j) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, h2, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Pointwise bound: for `a ≥ 0`, `(max (b - 2*a) 0)^2 ≤ max (b * (b - 2*a)) 0`. -/
lemma posPart_sq_le_max_bb2a {a b : ℤ} (ha : 0 ≤ a) :
    (max (b - 2 * a) 0) ^ 2 ≤ max (b * (b - 2 * a)) 0 := by
  by_cases h : 0 ≤ b - 2 * a
  · rw [max_eq_left h]
    have hle : (b - 2 * a) ^ 2 ≤ b * (b - 2 * a) := by nlinarith
    exact le_trans hle (le_max_left _ _)
  · have hlt : b - 2 * a < 0 := lt_of_not_ge h
    rw [max_eq_right (le_of_lt hlt)]
    norm_num

/-- Exact positive-part Cauchy-Schwarz lower bound under `B ≥ 2A`:
    `(B - 2A)^2 ≤ N_cells * ∑ max(b_i (b_i - 2 a_i), 0)`. -/
theorem posPart_cs_lower_bound {ι : Type*} (I : Finset ι) (a b : ι → ℤ)
    (ha : ∀ i ∈ I, 0 ≤ a i)
    (hB : 2 * ∑ i ∈ I, a i ≤ ∑ i ∈ I, b i) :
    (∑ i ∈ I, b i - 2 * ∑ i ∈ I, a i) ^ 2 ≤
      (I.card : ℤ) * ∑ i ∈ I, max (b i * (b i - 2 * a i)) 0 := by
  set f : ι → ℤ := fun i => max (b i - 2 * a i) 0
  have hsum_le : ∑ i ∈ I, b i - 2 * ∑ i ∈ I, a i ≤ ∑ i ∈ I, f i := by
    have hlin : ∑ i ∈ I, b i - 2 * ∑ i ∈ I, a i = ∑ i ∈ I, (b i - 2 * a i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlin]
    exact Finset.sum_le_sum (fun i _ => le_max_left _ _)
  have hnonneg : 0 ≤ ∑ i ∈ I, b i - 2 * ∑ i ∈ I, a i := by linarith
  have hsq_mono : (∑ i ∈ I, b i - 2 * ∑ i ∈ I, a i) ^ 2 ≤ (∑ i ∈ I, f i) ^ 2 :=
    pow_le_pow_left₀ hnonneg hsum_le 2
  have hcs := sq_sum_le_card_mul_sum_sq I f
  have hterm : ∑ i ∈ I, (f i) ^ 2 ≤ ∑ i ∈ I, max (b i * (b i - 2 * a i)) 0 :=
    Finset.sum_le_sum (fun i hi => posPart_sq_le_max_bb2a (ha i hi))
  have hcard_nonneg : (0 : ℤ) ≤ (I.card : ℤ) := Int.natCast_nonneg _
  calc (∑ i ∈ I, b i - 2 * ∑ i ∈ I, a i) ^ 2
      ≤ (∑ i ∈ I, f i) ^ 2 := hsq_mono
    _ ≤ (I.card : ℤ) * ∑ i ∈ I, (f i) ^ 2 := hcs
    _ ≤ (I.card : ℤ) * ∑ i ∈ I, max (b i * (b i - 2 * a i)) 0 :=
        mul_le_mul_of_nonneg_left hterm hcard_nonneg

/-- Counterexample showing `B ≥ 2A` does NOT imply nonnegative net sum `∑ b_i (b_i - 2 a_i)`:
    on two cells `(10, 15)` and `(1, 8)`, `2A = 22 ≤ 23 = B`, yet net sum is `-27 < 0`. -/
theorem net_sum_neg_despite_B_ge_two_A :
    let a : Fin 2 → ℤ := fun i => if i = 0 then 10 else 1
    let b : Fin 2 → ℤ := fun i => if i = 0 then 15 else 8
    (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧
    2 * (∑ i, a i) ≤ ∑ i, b i ∧
    ∑ i, b i * (b i - 2 * a i) < 0 := by
  decide

end
end D52Combined
