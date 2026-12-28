import CommonFibre50
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset CommonFibre50 ArithmeticFunction SurvivorBridge
open scoped Classical

namespace D54Sectors

noncomputable section

/-- Zero-spin dyadic signed sum `V(X)` on squarefree coprime-6 integers in `(X/2, X]`. -/
def V (X : ℕ) : ℤ :=
  ∑ n ∈ band X, moebius n

/-- Complementary `⌊√X⌋`-smooth band elements. -/
def smoothBand (X : ℕ) : Finset ℕ :=
  (band X).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ X.sqrt)

/-- Large-prime band elements (`∃ p > ⌊√X⌋` prime dividing `n`). -/
def largeBand (X : ℕ) : Finset ℕ :=
  (band X).filter (fun n => ∃ p, p.Prime ∧ X.sqrt < p ∧ p ∣ n)

/-- Primes in `(⌊√X⌋, X]`. -/
def largePrimes (X : ℕ) : Finset ℕ :=
  (Ioc X.sqrt X).filter Nat.Prime

def V_smooth (X : ℕ) : ℤ :=
  ∑ n ∈ smoothBand X, moebius n

def V_large (X : ℕ) : ℤ :=
  ∑ n ∈ largeBand X, moebius n

/-- Coprime-6 Mertens prefix `M_6(X)`. -/
def M6 (X : ℕ) : ℤ :=
  ∑ n ∈ (Ioc 0 X).filter (fun n => Squarefree n ∧ n.Coprime 6), moebius n

/-- Exact bridge to `CommonFibre50.wheelFibreSum`: summing `wheelFibreSum` over cores equals `V(X)`. -/
theorem sum_wheelFibreSum_eq_V (X y : ℕ) :
    ∑ m ∈ (band X).image (fun n => n / Nat.gcd n (wheel y)), wheelFibreSum X y m = V X := by
  unfold wheelFibreSum V
  exact Finset.sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem _ hn) _

/-- Any integer `n ≤ X` has at most one prime divisor `p > ⌊√X⌋`. -/
theorem unique_large_prime_divisor {X n p₁ p₂ : ℕ} (hn_pos : 0 < n) (hn_le : n ≤ X)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h1 : X.sqrt < p₁) (h2 : X.sqrt < p₂)
    (hd1 : p₁ ∣ n) (hd2 : p₂ ∣ n) : p₁ = p₂ := by
  by_contra hne
  have hcop : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hmul_dvd : p₁ * p₂ ∣ n := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hmul_le : p₁ * p₂ ≤ n := Nat.le_of_dvd hn_pos hmul_dvd
  have hsq : X < (X.sqrt + 1) * (X.sqrt + 1) := Nat.lt_succ_sqrt X
  have hge : (X.sqrt + 1) * (X.sqrt + 1) ≤ p₁ * p₂ :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Exact arbitrary-floor equivalence: for `9 ≤ X` and prime `p ∈ (⌊√X⌋, X]`,
`p * d ∈ band X ↔ d ∈ band (X / p)`. -/
theorem large_prime_cofactor_iff {X p d : ℕ} (hX : 9 ≤ X) (hp : p.Prime)
    (hp_lo : X.sqrt < p) :
    p * d ∈ band X ↔ d ∈ band (X / p) := by
  have h3_le : 3 ≤ X.sqrt := by
    have : 3 * 3 ≤ X := by omega
    exact Nat.le_sqrt.mpr this
  have hp5 : 5 ≤ p := by
    have h4 : 4 ≤ p := by omega
    have hne4 : p ≠ 4 := by intro h4'; subst h4'; exact absurd hp (by decide)
    omega
  have hp6 : p.Coprime 6 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (by decide) hd
    have hne6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp (by decide)
    have hp5eq : p = 5 := by omega
    subst hp5eq; exact absurd hd (by decide)
  have hIoc : (X / 2 < p * d ∧ p * d ≤ X) ↔ ((X / p) / 2 < d ∧ d ≤ X / p) := by
    have hdiv : (X / p) / 2 = X / (2 * p) := by
      rw [Nat.div_div_eq_div_mul, mul_comm p 2]
    rw [hdiv]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using h2)⟩
      by_contra hle
      push Not at hle
      have hmul := Nat.mul_le_mul_left (2 * p) hle
      have hleX : (2 * p) * (X / (2 * p)) ≤ X := Nat.mul_div_le X (2 * p)
      have : 2 * (p * d) ≤ X := by linarith
      omega
    · rintro ⟨h1, h2⟩
      have hhi : p * d ≤ X := by
        have := (Nat.le_div_iff_mul_le hp.pos).mp h2
        simpa [mul_comm] using this
      have hlo : X / 2 < p * d := by
        have hgt : X < (2 * p) * d := by
          have : X / (2 * p) + 1 ≤ d := by omega
          have hm := Nat.mul_le_mul_left (2 * p) this
          have hlt : X < (2 * p) * (X / (2 * p) + 1) := by
            have := Nat.lt_div_mul_add (a := X) (show 0 < 2 * p by omega)
            linarith
          linarith
        have hassoc : 2 * (p * d) = (2 * p) * d := by ring
        omega
      exact ⟨hlo, hhi⟩
  constructor
  · intro hmem
    obtain ⟨hI, hsq, hcop6⟩ := mem_filter.mp hmem
    have hI' := hIoc.mp (mem_Ioc.mp hI)
    exact mem_filter.mpr ⟨mem_Ioc.mpr hI', hsq.squarefree_of_dvd (dvd_mul_left d p),
      hcop6.coprime_dvd_left (dvd_mul_left d p)⟩
  · intro hmem
    obtain ⟨hI, hsq, hcop6⟩ := mem_filter.mp hmem
    have hI' := hIoc.mpr (mem_Ioc.mp hI)
    have hd_lt_p : d < p := by
      have hsqX : X < (X.sqrt + 1) * (X.sqrt + 1) := Nat.lt_succ_sqrt X
      have hpp : X < p * p := lt_of_lt_of_le hsqX (Nat.mul_le_mul (by omega) (by omega))
      by_contra hge
      push Not at hge
      have := Nat.mul_le_mul_left p hge
      omega
    have hpd_cop : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun hdvd => by
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0; simp at hI'
      exact not_le_of_gt hd_lt_p (Nat.le_of_dvd hd_pos hdvd))
    have hsq_pd : Squarefree (p * d) :=
      (Nat.squarefree_mul hpd_cop).mpr ⟨hp.squarefree, hsq⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr hI', hsq_pd, hp6.mul_left hcop6⟩

/-- Exact sign flip on every large-prime cofactor block: `μ(p * d) = -μ(d)`. -/
theorem large_prime_cofactor_moebius {X p d : ℕ} (hp : p.Prime) (hp_lo : X.sqrt < p)
    (hd : d ∈ band (X / p)) : moebius (p * d) = -moebius d := by
  obtain ⟨hI, _, _⟩ := mem_filter.mp hd
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
  have hd_pos : 0 < d := by omega
  have hpd_le : p * d ≤ X := by
    have := (Nat.le_div_iff_mul_le hp.pos).mp hhi
    simpa [mul_comm] using this
  have hd_lt_p : d < p := by
    have hsqX : X < (X.sqrt + 1) * (X.sqrt + 1) := Nat.lt_succ_sqrt X
    have hpp : X < p * p := lt_of_lt_of_le hsqX (Nat.mul_le_mul (by omega) (by omega))
    by_contra hge
    push Not at hge
    have := Nat.mul_le_mul_left p hge
    omega
  have hpd_cop : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun hdvd =>
    not_le_of_gt hd_lt_p (Nat.le_of_dvd hd_pos hdvd))
  rw [isMultiplicative_moebius.map_mul_of_coprime hpd_cop, moebius_apply_prime hp, neg_one_mul]

/-- Exact split `V(X) = V_smooth(X) + V_large(X)` for every `X`. -/
theorem V_eq_Vsmooth_add_Vlarge (X : ℕ) : V X = V_smooth X + V_large X := by
  unfold V V_smooth V_large smoothBand largeBand
  have hunion : band X =
      (band X).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ X.sqrt) ∪
      (band X).filter (fun n => ∃ p, p.Prime ∧ X.sqrt < p ∧ p ∣ n) := by
    ext n
    simp only [mem_union, mem_filter]
    constructor
    · intro hn
      by_cases h : ∃ p, p.Prime ∧ X.sqrt < p ∧ p ∣ n
      · exact Or.inr ⟨hn, h⟩
      · left
        refine ⟨hn, fun p hp hd => ?_⟩
        by_contra hgt
        push Not at hgt
        exact h ⟨p, hp, hgt, hd⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hdisj : Disjoint
      ((band X).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ X.sqrt))
      ((band X).filter (fun n => ∃ p, p.Prime ∧ X.sqrt < p ∧ p ∣ n)) := by
    refine disjoint_left.mpr (fun n h1 h2 => ?_)
    obtain ⟨_, hall⟩ := mem_filter.mp h1
    obtain ⟨_, p, hp, hgt, hd⟩ := mem_filter.mp h2
    have := hall p hp hd
    omega
  conv_lhs => rw [hunion]
  rw [sum_union hdisj]

/-- Exact large-prime sector identity for all `X ≥ 9`:
`V_large(X) = - ∑_{p ∈ largePrimes X} V(X / p)`. -/
theorem V_large_eq_neg_sum_primes {X : ℕ} (hX : 9 ≤ X) :
    V_large X = -∑ p ∈ largePrimes X, V (X / p) := by
  unfold V_large
  -- Partition `largeBand X` as the disjoint biUnion over `p ∈ largePrimes X` of `image (p * ·) (band (X / p))`
  have hpart : largeBand X =
      (largePrimes X).biUnion (fun p => (band (X / p)).image (fun d => p * d)) := by
    ext n
    simp only [largeBand, largePrimes, mem_filter, mem_biUnion, mem_image, mem_Ioc]
    constructor
    · rintro ⟨hn_band, p, hp, hp_lo, hdvd⟩
      obtain ⟨hI, _, _⟩ := mem_filter.mp hn_band
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
      have hn_pos : 0 < n := by omega
      have hp_le : p ≤ X := (Nat.le_of_dvd hn_pos hdvd).trans hhi
      obtain ⟨d, rfl⟩ := hdvd
      refine ⟨p, ⟨⟨hp_lo, hp_le⟩, hp⟩, d, ?_, rfl⟩
      exact (large_prime_cofactor_iff hX hp hp_lo).mp hn_band
    · rintro ⟨p, ⟨⟨hp_lo, _⟩, hp⟩, d, hd, rfl⟩
      exact ⟨(large_prime_cofactor_iff hX hp hp_lo).mpr hd, p, hp, hp_lo, dvd_mul_right p d⟩
  have hdisj : (largePrimes X : Set ℕ).PairwiseDisjoint
      (fun p => (band (X / p)).image (fun d => p * d)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine disjoint_left.mpr (fun n hn₁ hn₂ => ?_)
    obtain ⟨d₁, hd₁, rfl⟩ := mem_image.mp hn₁
    obtain ⟨d₂, hd₂, heq⟩ := mem_image.mp hn₂
    obtain ⟨hI₁, hpr₁⟩ := mem_filter.mp hp₁
    obtain ⟨hI₂, hpr₂⟩ := mem_filter.mp hp₂
    have hmem₁ := (large_prime_cofactor_iff hX hpr₁ (mem_Ioc.mp hI₁).1).mpr hd₁
    obtain ⟨hIn, _, _⟩ := mem_filter.mp hmem₁
    have hn_pos : 0 < p₁ * d₁ := by have := (mem_Ioc.mp hIn).1; omega
    have hn_le : p₁ * d₁ ≤ X := (mem_Ioc.mp hIn).2
    have hdvd₂ : p₂ ∣ p₁ * d₁ := ⟨d₂, heq.symm⟩
    exact hne (unique_large_prime_divisor hn_pos hn_le hpr₁ hpr₂
      (mem_Ioc.mp hI₁).1 (mem_Ioc.mp hI₂).1 (dvd_mul_right p₁ d₁) hdvd₂)
  rw [hpart, sum_biUnion hdisj, ← sum_neg_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  obtain ⟨hI, hpr⟩ := mem_filter.mp hp
  rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpr.pos h)]
  unfold V
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun d hd => ?_)
  exact large_prime_cofactor_moebius hpr (mem_Ioc.mp hI).1 hd

/-- Full exact decomposition for all `X ≥ 9` (arbitrary endpoints and floors). -/
theorem V_eq_Vsmooth_sub_sum_primes {X : ℕ} (hX : 9 ≤ X) :
    V X = V_smooth X - ∑ p ∈ largePrimes X, V (X / p) := by
  rw [V_eq_Vsmooth_add_Vlarge, V_large_eq_neg_sum_primes hX, sub_eq_add_neg]

/-- Exact quotient-order grouping: `∑_{p ∈ largePrimes X} V(X / p) = ∑_{k=1}^{⌊√X⌋} V(k) · Δπ(X; k)`. -/
theorem sum_primes_eq_order_grouped (X : ℕ) :
    ∑ p ∈ largePrimes X, V (X / p) =
      ∑ k ∈ Icc 1 X.sqrt, V k *
        (((Ioc (max X.sqrt (X / (k + 1))) (X / k)).filter Nat.Prime).card : ℤ) := by
  have hmaps : ∀ p ∈ largePrimes X, X / p ∈ Icc 1 X.sqrt := by
    intro p hp
    obtain ⟨hI, hpr⟩ := mem_filter.mp hp
    obtain ⟨hp_lo, hp_hi⟩ := mem_Ioc.mp hI
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hpr.pos).mpr (by omega), ?_⟩
    have hlt : X / p < X.sqrt + 1 := by
      rw [Nat.div_lt_iff_lt_mul hpr.pos]
      have hsqX : X < (X.sqrt + 1) * (X.sqrt + 1) := Nat.lt_succ_sqrt X
      have hle : (X.sqrt + 1) * (X.sqrt + 1) ≤ (X.sqrt + 1) * p :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl (fun k hk => ?_)
  obtain ⟨hk1, hk_sq⟩ := mem_Icc.mp hk
  have hfib : (largePrimes X).filter (fun p => X / p = k) =
      (Ioc (max X.sqrt (X / (k + 1))) (X / k)).filter Nat.Prime := by
    ext p
    simp only [largePrimes, mem_filter, mem_Ioc, max_lt_iff]
    constructor
    · rintro ⟨⟨⟨hp_lo, hp_hi⟩, hpr⟩, hdiv⟩
      refine ⟨⟨⟨hp_lo, ?_⟩, ?_⟩, hpr⟩
      · by_contra hle
        push Not at hle
        have hm : (k + 1) * p ≤ X := by
          have := (Nat.le_div_iff_mul_le (show 0 < k + 1 by omega)).mp hle
          simpa [mul_comm] using this
        have hge : k + 1 ≤ X / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa [mul_comm] using hm)
        omega
      · rw [Nat.le_div_iff_mul_le (show 0 < k by omega)]
        have : p * (X / p) ≤ X := Nat.mul_div_le X p
        rw [hdiv] at this
        simpa [mul_comm] using this
    · rintro ⟨⟨⟨hp_lo, hp_gt⟩, hp_le⟩, hpr⟩
      have hkp : k * p ≤ X := by
        have := (Nat.le_div_iff_mul_le (show 0 < k by omega)).mp hp_le
        simpa [mul_comm] using this
      have hp_leX : p ≤ X := by
        have : 1 * p ≤ k * p := Nat.mul_le_mul_right p hk1
        omega
      have hk1p : X < (k + 1) * p := by
        have h1 : X / (k + 1) + 1 ≤ p := by omega
        have hm := Nat.mul_le_mul_left (k + 1) h1
        have hlt : X < (k + 1) * (X / (k + 1) + 1) := by
          have := Nat.lt_div_mul_add (a := X) (show 0 < k + 1 by omega)
          linarith
        linarith
      have hdiv : X / p = k := by
        have hge : k ≤ X / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa [mul_comm] using hkp)
        have hlt : X / p < k + 1 := (Nat.div_lt_iff_lt_mul hpr.pos).mpr (by simpa [mul_comm] using hk1p)
        omega
      exact ⟨⟨⟨hp_lo, hp_leX⟩, hpr⟩, hdiv⟩
  have hconst : ∑ p ∈ (largePrimes X).filter (fun p => X / p = k), V (X / p) =
      ∑ _p ∈ (largePrimes X).filter (fun p => X / p = k), V k :=
    sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])
  rw [hconst, hfib, sum_const, nsmul_eq_mul, mul_comm]

/-- Exact dyadic step: `M6 X = V X + M6 (X / 2)`. -/
theorem M6_eq_V_add_M6_half (X : ℕ) : M6 X = V X + M6 (X / 2) := by
  unfold M6 V band
  have hunion : (Ioc 0 X).filter (fun n => Squarefree n ∧ n.Coprime 6) =
      (Ioc (X / 2) X).filter (fun n => Squarefree n ∧ n.Coprime 6) ∪
      (Ioc 0 (X / 2)).filter (fun n => Squarefree n ∧ n.Coprime 6) := by
    ext n
    simp only [mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, hX⟩, hprop⟩
      by_cases h : X / 2 < n
      · exact Or.inl ⟨⟨h, hX⟩, hprop⟩
      · exact Or.inr ⟨⟨h0, by omega⟩, hprop⟩
    · rintro (⟨⟨h1, h2⟩, hprop⟩ | ⟨⟨h1, h2⟩, hprop⟩)
      · exact ⟨⟨by omega, h2⟩, hprop⟩
      · exact ⟨⟨h1, by omega⟩, hprop⟩
  have hdisj : Disjoint
      ((Ioc (X / 2) X).filter (fun n => Squarefree n ∧ n.Coprime 6))
      ((Ioc 0 (X / 2)).filter (fun n => Squarefree n ∧ n.Coprime 6)) := by
    refine disjoint_left.mpr (fun n h1 h2 => ?_)
    have := (mem_Ioc.mp (mem_filter.mp h1).1).1
    have := (mem_Ioc.mp (mem_filter.mp h2).1).2
    omega
  conv_lhs => rw [hunion]
  rw [sum_union hdisj]

/-- Exact dyadic telescoping bound: `|M6(X)| ≤ ∑_{j=0}^{X} |V(X / 2^j)|`,
linking any uniform bound on `V(X)` directly to the coprime-6 Mertens function `M6(X)`. -/
theorem abs_M6_le_sum_dyadic_V : ∀ X : ℕ, |M6 X| ≤ ∑ j ∈ range (X + 1), |V (X / 2 ^ j)| := by
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hX0 : X = 0
    · subst hX0
      simp [M6, V, band]
    · have hhalf_lt : X / 2 < X := Nat.div_lt_self (by omega) (by decide)
      have hstep := M6_eq_V_add_M6_half X
      have htri : |M6 X| ≤ |V X| + |M6 (X / 2)| := by
        rw [hstep]; exact abs_add_le _ _
      have hih := ih (X / 2) hhalf_lt
      have hshift : ∑ j ∈ range (X / 2 + 1), |V ((X / 2) / 2 ^ j)| ≤
          ∑ j ∈ range X, |V (X / 2 ^ (j + 1))| := by
        have hsub : range (X / 2 + 1) ⊆ range X := by
          intro j hj; exact mem_range.mpr (by have := mem_range.mp hj; omega)
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun j => |V (X / 2 ^ (j + 1))|) hsub
          (fun j _ _ => abs_nonneg (V (X / 2 ^ (j + 1))))
        refine le_trans (le_of_eq ?_) hle
        refine sum_congr rfl (fun j _ => ?_)
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hsplit_range : ∑ j ∈ range (X + 1), |V (X / 2 ^ j)| =
          |V X| + ∑ j ∈ range X, |V (X / 2 ^ (j + 1))| := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      linarith

end

end D54Sectors
