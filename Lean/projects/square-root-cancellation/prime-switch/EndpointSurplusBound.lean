import LargePairBoundary
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
# Endpoint packing and the remaining signed surplus (`psSurplus`)

Formalizes in Lean 4.35.0 (no `sorry`, no custom axioms):
1. Coprime `y`-smooth / `y`-rough factorization of integers in `(X / 2, X]`.
2. Cancellation of complete opposite-sign paired smooth labels, yielding the
   exact signed identity `bandSum X = endpointSum + (unpairedLargeSum + smallLabelSum)`.
3. The `(3 / 2) * sqrt X` bound on `endpointSum` directly via
   `LargePairBoundary.clipped_card_le` at `A = Nat.sqrt (X - 1) + 1`.
4. Exact equivalence `SurplusCancellation ↔ BandCancellation ↔ RealBandCancellation`
   for arbitrary prime cutoff schedules `y(X)` and valid disjoint opposite-sign
   large-label families.
5. Formal square-shell cutoff-averaging reduction (`|bandSum t - shellMean B| ≤ B`
   and `BandCancellation ↔ ShellMeanCancellation`), replacing the prose deduction
   in `BRIDGE_AUDIT.md`.

Prepared by Vision seat (`antigravity:vision`) for `saphir`.
-/

noncomputable section

open Finset
open scoped ArithmeticFunction.Moebius BigOperators

namespace EndpointSurplusBound

/-! ## 1. Band observable and `y`-smooth / `y`-rough factorization -/

/-- Signed prime-to-six Möbius weight at integer `n`. -/
def bandTerm (n : ℕ) : ℤ :=
  if Nat.Coprime n 6 then (ArithmeticFunction.moebius n : ℤ) else 0

/-- Dyadic coprime-to-six Möbius band `V(X) = ∑_{X/2 < n ≤ X, (n,6)=1} μ(n)`. -/
def bandSum (X : ℕ) : ℤ :=
  ∑ n ∈ Finset.Ioc (X / 2) X, bandTerm n

/-- Real-cutoff dyadic band `V_ℝ(x) = ∑_{⌊x/2⌋₊ < n ≤ ⌊x⌋₊, (n,6)=1} μ(n)`. -/
def realBandSum (x : ℝ) : ℤ :=
  ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, bandTerm n

lemma bandTerm_abs_le_one (n : ℕ) : |bandTerm n| ≤ 1 := by
  unfold bandTerm
  split_ifs
  · by_cases hs : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
      rcases neg_one_pow_eq_or (R := ℤ) (ArithmeticFunction.cardFactors n) with h | h <;>
        · rw [h]; norm_num
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
      norm_num
  · norm_num

lemma floor_div_two_eq (x : ℝ) (hx : 0 ≤ x) : ⌊x / 2⌋₊ = ⌊x⌋₊ / 2 := by
  apply (Nat.floor_eq_iff (by positivity)).mpr
  have hk := Nat.floor_le hx
  have hk1 := Nat.lt_floor_add_one x
  set k := ⌊x⌋₊
  constructor
  · have h1 : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self k 2
    linarith
  · have h2 : (k + 1 : ℝ) / 2 ≤ ((k / 2 + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have hnat : k + 1 ≤ (k / 2 + 1) * 2 := by omega
      exact_mod_cast hnat
    push_cast at h2 ⊢
    linarith

lemma realBandSum_eq_bandSum (x : ℝ) (hx : 0 ≤ x) :
    realBandSum x = bandSum ⌊x⌋₊ := by
  unfold realBandSum bandSum
  rw [floor_div_two_eq x hx]

private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have hprod_pos : ∏ p ∈ n.primeFactors, p ^ n.factorization p ≠ 0 := by
    refine (Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'
  refine Nat.eq_of_factorization_eq hprod_pos hn fun q => ?_
  have hsup : (∏ p ∈ n.primeFactors, p ^ n.factorization p).factorization = n.factorization := by
    change (n.factorization.prod fun p k => p ^ k).factorization = n.factorization
    exact Nat.factorization_prod_pow_eq_self fun p hp =>
      Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  rw [hsup]

/-- The `y`-smooth part of `n`: product of prime-power factors with prime `p ≤ y`. -/
def smoothPart (y n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≤ y), p ^ (n.factorization p)

/-- The `y`-rough part of `n`: product of prime-power factors with prime `p > y`. -/
def roughPart (y n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ y), p ^ (n.factorization p)

lemma smoothPart_pos (y n : ℕ) : 0 < smoothPart y n := by
  unfold smoothPart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma roughPart_pos (y n : ℕ) : 0 < roughPart y n := by
  unfold roughPart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma smoothPart_mul_roughPart (y : ℕ) {n : ℕ} (hn : n ≠ 0) :
    smoothPart y n * roughPart y n = n := by
  unfold smoothPart roughPart
  rw [Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ y)]
  exact prod_primeFactors_pow_eq_self hn

lemma coprime_of_primeFactors_disjoint {a m y : ℕ} (ha0 : a ≠ 0) (hm0 : m ≠ 0)
    (ha : ∀ p ∈ a.primeFactors, p ≤ y) (hm : ∀ p ∈ m.primeFactors, y < p) :
    Nat.Coprime a m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hle := ha p (Nat.mem_primeFactors.mpr ⟨hp, (Nat.dvd_gcd_iff.mp hpdvd).1, ha0⟩)
  have hgt := hm p (Nat.mem_primeFactors.mpr ⟨hp, (Nat.dvd_gcd_iff.mp hpdvd).2, hm0⟩)
  omega

lemma bandTerm_mul_of_coprime {a m : ℕ} (hcop : Nat.Coprime a m) :
    bandTerm (a * m) = bandTerm a * bandTerm m := by
  simp only [bandTerm, Nat.coprime_mul_iff_left]
  by_cases ha : Nat.Coprime a 6
  · by_cases hm : Nat.Coprime m 6
    · rw [ite_eq_left ⟨ha, hm⟩, ite_eq_left ha, ite_eq_left hm]
      exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    · rw [ite_eq_right (fun h => hm h.2), ite_eq_right hm, mul_zero]
  · rw [ite_eq_right (fun h => ha h.1), ite_eq_right ha, zero_mul]

lemma smoothPart_primeFactors_le (y n : ℕ) :
    ∀ p ∈ (smoothPart y n).primeFactors, p ≤ y := by
  intro p hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  unfold smoothPart at hp_dvd
  obtain ⟨q, hq, hq_dvd⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hp_dvd
  have hq_m := Finset.mem_filter.mp hq
  have hq_prime := Nat.prime_of_mem_primeFactors hq_m.1
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp
    (hp_prime.dvd_of_dvd_pow hq_dvd)
  exact hpq ▸ hq_m.2

lemma roughPart_primeFactors_gt (y n : ℕ) :
    ∀ p ∈ (roughPart y n).primeFactors, y < p := by
  intro p hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  unfold roughPart at hp_dvd
  obtain ⟨q, hq, hq_dvd⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hp_dvd
  have hq_m := Finset.mem_filter.mp hq
  have hq_prime := Nat.prime_of_mem_primeFactors hq_m.1
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp
    (hp_prime.dvd_of_dvd_pow hq_dvd)
  exact hpq ▸ lt_of_not_ge hq_m.2

lemma smoothPart_mul_eq_left {y a m : ℕ} (ha0 : a ≠ 0) (hm0 : m ≠ 0)
    (ha : ∀ p ∈ a.primeFactors, p ≤ y) (hm : ∀ p ∈ m.primeFactors, y < p) :
    smoothPart y (a * m) = a := by
  unfold smoothPart
  have hpf : (a * m).primeFactors.filter (fun p => p ≤ y) = a.primeFactors := by
    ext p
    rw [Finset.mem_filter, Nat.primeFactors_mul ha0 hm0, Finset.mem_union]
    constructor
    · rintro ⟨hpa | hpm, hle⟩
      · exact hpa
      · exact False.elim (not_lt_of_ge hle (hm p hpm))
    · intro hpa
      exact ⟨Or.inl hpa, ha p hpa⟩
  rw [hpf]
  calc
    ∏ p ∈ a.primeFactors, p ^ (a * m).factorization p
        = ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [Nat.factorization_mul ha0 hm0, Finsupp.coe_add, Pi.add_apply]
          have hpm : p ∉ m.primeFactors := fun hm_mem =>
            not_lt_of_ge (ha p hp) (hm p hm_mem)
          have hfm : m.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (fun h => hpm (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors hp, h, hm0⟩))
          rw [hfm, add_zero]
    _ = a := prod_primeFactors_pow_eq_self ha0

lemma roughPart_mul_eq_right {y a m : ℕ} (ha0 : a ≠ 0) (hm0 : m ≠ 0)
    (ha : ∀ p ∈ a.primeFactors, p ≤ y) (hm : ∀ p ∈ m.primeFactors, y < p) :
    roughPart y (a * m) = m := by
  have hmul : smoothPart y (a * m) * roughPart y (a * m) = a * m :=
    smoothPart_mul_roughPart y (mul_ne_zero ha0 hm0)
  rw [smoothPart_mul_eq_left ha0 hm0 ha hm] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) hmul

/-! ## 2. Exact endpoint + surplus decomposition and `3/2 * sqrt X` bound -/

/-- Valid family of disjoint opposite-sign `y`-smooth large labels at threshold `A`. -/
structure ValidPairing {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (A y : ℕ) : Prop where
  pos_A : 0 < A
  ge_A : ∀ i ∈ s, A ≤ a i
  lt_pair : ∀ i ∈ s, a i < b i
  strict_disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i < a j ∨ b j < a i
  smooth_a : ∀ i ∈ s, ∀ p ∈ (a i).primeFactors, p ≤ y
  smooth_b : ∀ i ∈ s, ∀ p ∈ (b i).primeFactors, p ≤ y
  opposite_weight : ∀ i ∈ s, bandTerm (a i) + bandTerm (b i) = 0

lemma ValidPairing.disjoint {ι : Type*} {s : Finset ι} {a b : ι → ℕ} {A y : ℕ}
    (hv : ValidPairing s a b A y) : LargePairBoundary.DisjointLabels s a b :=
  fun i hi j hj hne => (hv.strict_disjoint i hi j hj hne).elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)

lemma ValidPairing.a_inj {ι : Type*} {s : Finset ι} {a b : ι → ℕ} {A y : ℕ}
    (hv : ValidPairing s a b A y) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (h : a i = a j) :
    i = j := by
  by_contra hne
  rcases hv.disjoint i hi j hj hne with hij | hji
  · have := hv.lt_pair i hi; omega
  · have := hv.lt_pair j hj; omega

lemma ValidPairing.b_inj {ι : Type*} {s : Finset ι} {a b : ι → ℕ} {A y : ℕ}
    (hv : ValidPairing s a b A y) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (h : b i = b j) :
    i = j := by
  by_contra hne
  rcases hv.disjoint i hi j hj hne with hij | hji
  · have := hv.lt_pair j hj; omega
  · have := hv.lt_pair i hi; omega

lemma ValidPairing.a_ne_b {ι : Type*} {s : Finset ι} {a b : ι → ℕ} {A y : ℕ}
    (hv : ValidPairing s a b A y) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    a i ≠ b j := by
  by_cases heq : i = j
  · subst heq; exact ne_of_lt (hv.lt_pair i hi)
  · intro heq_val
    rcases hv.strict_disjoint i hi j hj heq with hij | hji
    · have h1 := hv.lt_pair i hi
      have h2 := hv.lt_pair j hj
      omega
    · have h1 := hv.lt_pair i hi
      have h2 := hv.lt_pair j hj
      omega

/-- Set of `y`-rough cofactors `1 ≤ m ≤ X`. -/
noncomputable def roughPool (y X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun m => ∀ p ∈ m.primeFactors, y < p)

/-- Smooth labels that appear in the opposite-sign pairing `s`. -/
noncomputable def pairedLabels {ι : Type*} (s : Finset ι) (a b : ι → ℕ) : Finset ℕ := by
  classical
  exact s.biUnion (fun i => {a i, b i})

/-- Signed contribution `E_y(X)` of clipped incomplete pairs (`LargePairBoundary.clipped`). -/
noncomputable def endpointSum {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (y X : ℕ) : ℤ := by
  classical
  exact ∑ x ∈ LargePairBoundary.clipped s (roughPool y X) a b X,
    if LargePairBoundary.InBand X (a x.1) x.2 then bandTerm (a x.1 * x.2)
    else bandTerm (b x.1 * x.2)

/-- Signed contribution `U_y(X)` of unpaired large smooth labels (`≥ A`). -/
noncomputable def unpairedLargeSum {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (A y X : ℕ) : ℤ := by
  classical
  exact ∑ n ∈ (Finset.Ioc (X / 2) X).filter
    (fun n => A ≤ smoothPart y n ∧ smoothPart y n ∉ pairedLabels s a b), bandTerm n

/-- Signed contribution `L_y(X)` of small smooth labels (`< A`). -/
noncomputable def smallLabelSum (A y X : ℕ) : ℤ :=
  ∑ n ∈ (Finset.Ioc (X / 2) X).filter (fun n => smoothPart y n < A), bandTerm n

/-- Combined remaining signed surplus `U_y(X) + L_y(X)`. -/
noncomputable def surplusSum {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (A y X : ℕ) : ℤ :=
  unpairedLargeSum s a b A y X + smallLabelSum A y X

open Classical in
private lemma sum_smooth_side_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (y X : ℕ) (hf_pos : ∀ i ∈ s, 0 < f i) (hf_smooth : ∀ i ∈ s, ∀ p ∈ (f i).primeFactors, p ≤ y)
    (hf_inj : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) :
    ∑ x ∈ (s ×ˢ roughPool y X).filter (fun x => LargePairBoundary.InBand X (f x.1) x.2),
        bandTerm (f x.1 * x.2) =
      ∑ n ∈ (Finset.Ioc (X / 2) X).filter (fun n => ∃ i ∈ s, smoothPart y n = f i),
        bandTerm n := by
  refine Finset.sum_bij (fun x _ => f x.1 * x.2) ?_ ?_ ?_ ?_
  · intro x hx
    have hx_f := Finset.mem_filter.mp hx
    have hx_p := Finset.mem_product.mp hx_f.1
    have hm_f := Finset.mem_filter.mp hx_p.2
    have hm0 : x.2 ≠ 0 := by have := (Finset.mem_Icc.mp hm_f.1).1; omega
    have ha0 : f x.1 ≠ 0 := (hf_pos x.1 hx_p.1).ne'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hx_f.2, ?_⟩
    exact ⟨x.1, hx_p.1, smoothPart_mul_eq_left ha0 hm0 (hf_smooth x.1 hx_p.1) hm_f.2⟩
  · intro x hx z hz heq
    have hx_p := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have hz_p := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    have hmx_f := Finset.mem_filter.mp hx_p.2
    have hmz_f := Finset.mem_filter.mp hz_p.2
    have hmx0 : x.2 ≠ 0 := by have := (Finset.mem_Icc.mp hmx_f.1).1; omega
    have hmz0 : z.2 ≠ 0 := by have := (Finset.mem_Icc.mp hmz_f.1).1; omega
    have hfx0 : f x.1 ≠ 0 := (hf_pos x.1 hx_p.1).ne'
    have hfz0 : f z.1 ≠ 0 := (hf_pos z.1 hz_p.1).ne'
    have hsm_x := smoothPart_mul_eq_left hfx0 hmx0 (hf_smooth x.1 hx_p.1) hmx_f.2
    have hsm_z := smoothPart_mul_eq_left hfz0 hmz0 (hf_smooth z.1 hz_p.1) hmz_f.2
    have hrg_x := roughPart_mul_eq_right hfx0 hmx0 (hf_smooth x.1 hx_p.1) hmx_f.2
    have hrg_z := roughPart_mul_eq_right hfz0 hmz0 (hf_smooth z.1 hz_p.1) hmz_f.2
    have hf_eq : f x.1 = f z.1 := by rw [← hsm_x, ← hsm_z, heq]
    have hm_eq : x.2 = z.2 := by rw [← hrg_x, ← hrg_z, heq]
    exact Prod.ext (hf_inj x.1 hx_p.1 z.1 hz_p.1 hf_eq) hm_eq
  · intro n hn
    have hn_f := Finset.mem_filter.mp hn
    have hn_ioc := Finset.mem_Ioc.mp hn_f.1
    have hn0 : n ≠ 0 := by omega
    obtain ⟨i, hi, hsm⟩ := hn_f.2
    have hmul : f i * roughPart y n = n := by rw [← hsm]; exact smoothPart_mul_roughPart y hn0
    have hr_le : roughPart y n ≤ X := by
      have : roughPart y n ≤ f i * roughPart y n := Nat.le_mul_of_pos_left _ (hf_pos i hi)
      omega
    have hpool : roughPart y n ∈ roughPool y X := by
      unfold roughPool
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨roughPart_pos y n, hr_le⟩, roughPart_primeFactors_gt y n⟩
    refine ⟨(i, roughPart y n), ?_, hmul⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hpool⟩, ?_⟩
    simpa [LargePairBoundary.InBand, hmul] using hn_ioc
  · intro _ _; rfl

/-- Exact band decomposition: complete opposite-sign pairs cancel identically, leaving
`bandSum X = endpointSum + (unpairedLargeSum + smallLabelSum)`. -/
theorem bandSum_eq_endpoint_add_surplus {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℕ) (A y X : ℕ) (hv : ValidPairing s a b A y) :
    bandSum X = endpointSum s a b y X + surplusSum s a b A y X := by
  classical
  have hpart1 :
      bandSum X =
        (∑ n ∈ (Finset.Ioc (X / 2) X).filter (fun n => smoothPart y n ∈ pairedLabels s a b),
          bandTerm n) +
        (∑ n ∈ (Finset.Ioc (X / 2) X).filter (fun n => smoothPart y n ∉ pairedLabels s a b),
          bandTerm n) := by
    unfold bandSum
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Ioc (X / 2) X)
      (fun n => smoothPart y n ∈ pairedLabels s a b) bandTerm).symm
  have hpart2 :
      (∑ n ∈ (Finset.Ioc (X / 2) X).filter (fun n => smoothPart y n ∉ pairedLabels s a b),
          bandTerm n) = surplusSum s a b A y X := by
    unfold surplusSum unpairedLargeSum smallLabelSum
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      ((Finset.Ioc (X / 2) X).filter (fun n => smoothPart y n ∉ pairedLabels s a b))
      (fun n => A ≤ smoothPart y n) bandTerm).symm
    have hfilt1 :
        ((Finset.Ioc (X / 2) X).filter (fun n => smoothPart y n ∉ pairedLabels s a b)).filter
          (fun n => A ≤ smoothPart y n) =
          (Finset.Ioc (X / 2) X).filter
            (fun n => A ≤ smoothPart y n ∧ smoothPart y n ∉ pairedLabels s a b) := by
      ext n; simp only [Finset.mem_filter]; tauto
    have hfilt2 :
        ((Finset.Ioc (X / 2) X).filter (fun n => smoothPart y n ∉ pairedLabels s a b)).filter
          (fun n => ¬ A ≤ smoothPart y n) =
          (Finset.Ioc (X / 2) X).filter (fun n => smoothPart y n < A) := by
      ext n
      simp only [Finset.mem_filter, not_le]
      constructor
      · rintro ⟨⟨hn, _⟩, hlt⟩; exact ⟨hn, hlt⟩
      · rintro ⟨hn, hlt⟩
        refine ⟨⟨hn, ?_⟩, hlt⟩
        intro hmem
        simp only [pairedLabels, Finset.mem_biUnion, Finset.mem_insert,
          Finset.mem_singleton] at hmem
        obtain ⟨i, hi, hsm⟩ := hmem
        have hAi := hv.ge_A i hi
        have hlti := hv.lt_pair i hi
        rcases hsm with h | h <;> omega
    rw [hfilt1, hfilt2] at hsplit
    exact hsplit
  have ha_pos : ∀ i ∈ s, 0 < a i := fun i hi => lt_of_lt_of_le hv.pos_A (hv.ge_A i hi)
  have hb_pos : ∀ i ∈ s, 0 < b i := fun i hi => lt_trans (ha_pos i hi) (hv.lt_pair i hi)
  have hleft := sum_smooth_side_eq s a y X ha_pos hv.smooth_a (fun i hi j hj => hv.a_inj hi hj)
  have hright := sum_smooth_side_eq s b y X hb_pos hv.smooth_b (fun i hi j hj => hv.b_inj hi hj)
  have hp_union :
      (Finset.Ioc (X / 2) X).filter (fun n => smoothPart y n ∈ pairedLabels s a b) =
        (Finset.Ioc (X / 2) X).filter (fun n => ∃ i ∈ s, smoothPart y n = a i) ∪
        (Finset.Ioc (X / 2) X).filter (fun n => ∃ i ∈ s, smoothPart y n = b i) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, pairedLabels, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, i, hi, hsm | hsm⟩
      · exact Or.inl ⟨hn, i, hi, hsm⟩
      · exact Or.inr ⟨hn, i, hi, hsm⟩
    · rintro (⟨hn, i, hi, hsm⟩ | ⟨hn, i, hi, hsm⟩)
      · exact ⟨hn, i, hi, Or.inl hsm⟩
      · exact ⟨hn, i, hi, Or.inr hsm⟩
  have hp_disj :
      Disjoint
        ((Finset.Ioc (X / 2) X).filter (fun n => ∃ i ∈ s, smoothPart y n = a i))
        ((Finset.Ioc (X / 2) X).filter (fun n => ∃ i ∈ s, smoothPart y n = b i)) := by
    rw [Finset.disjoint_left]
    rintro n hn1 hn2
    obtain ⟨i, hi, h1⟩ := (Finset.mem_filter.mp hn1).2
    obtain ⟨j, hj, h2⟩ := (Finset.mem_filter.mp hn2).2
    exact hv.a_ne_b hi hj (h1.symm.trans h2)
  have hpaired_eq_sum :
      (∑ n ∈ (Finset.Ioc (X / 2) X).filter (fun n => smoothPart y n ∈ pairedLabels s a b),
          bandTerm n) =
        ∑ x ∈ s ×ˢ roughPool y X,
          ((if LargePairBoundary.InBand X (a x.1) x.2 then bandTerm (a x.1 * x.2) else 0) +
           (if LargePairBoundary.InBand X (b x.1) x.2 then bandTerm (b x.1 * x.2) else 0)) := by
    rw [hp_union, Finset.sum_union hp_disj, ← hleft, ← hright]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  have hclip_eq :
      (∑ x ∈ s ×ˢ roughPool y X,
          ((if LargePairBoundary.InBand X (a x.1) x.2 then bandTerm (a x.1 * x.2) else 0) +
           (if LargePairBoundary.InBand X (b x.1) x.2 then bandTerm (b x.1 * x.2) else 0))) =
        endpointSum s a b y X := by
    unfold endpointSum LargePairBoundary.clipped
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_p := Finset.mem_product.mp hx
    have hm_f : x.2 ∈ Finset.Icc 1 X ∧ ∀ p ∈ x.2.primeFactors, y < p := by
      simpa [roughPool] using Finset.mem_filter.mp hx_p.2
    have hm_pos : 0 < x.2 := (Finset.mem_Icc.mp hm_f.1).1
    have hcopA := coprime_of_primeFactors_disjoint (ha_pos x.1 hx_p.1).ne' hm_pos.ne'
      (hv.smooth_a x.1 hx_p.1) hm_f.2
    have hcopB := coprime_of_primeFactors_disjoint (hb_pos x.1 hx_p.1).ne' hm_pos.ne'
      (hv.smooth_b x.1 hx_p.1) hm_f.2
    by_cases ha_in : LargePairBoundary.InBand X (a x.1) x.2 <;>
      by_cases hb_in : LargePairBoundary.InBand X (b x.1) x.2
    · have hcancel : bandTerm (a x.1 * x.2) + bandTerm (b x.1 * x.2) = 0 := by
        rw [bandTerm_mul_of_coprime hcopA, bandTerm_mul_of_coprime hcopB, ← add_mul,
          hv.opposite_weight x.1 hx_p.1, zero_mul]
      simp [hm_pos, ha_in, hb_in, hcancel]
    · simp [hm_pos, ha_in, hb_in]
    · simp [hm_pos, ha_in, hb_in]
    · simp [hm_pos, ha_in, hb_in]
  rw [hpart1, hpart2, hpaired_eq_sum, hclip_eq]

/-- Clipped endpoint sum has absolute value at most `#(LargePairBoundary.clipped ...)`. -/
theorem endpointSum_abs_le_card {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (y X : ℕ) :
    |endpointSum s a b y X| ≤ ((LargePairBoundary.clipped s (roughPool y X) a b X).card : ℤ) := by
  classical
  unfold endpointSum
  calc
    |∑ x ∈ LargePairBoundary.clipped s (roughPool y X) a b X,
        if LargePairBoundary.InBand X (a x.1) x.2 then bandTerm (a x.1 * x.2)
        else bandTerm (b x.1 * x.2)|
        ≤ ∑ x ∈ LargePairBoundary.clipped s (roughPool y X) a b X,
            |if LargePairBoundary.InBand X (a x.1) x.2 then bandTerm (a x.1 * x.2)
             else bandTerm (b x.1 * x.2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ LargePairBoundary.clipped s (roughPool y X) a b X, (1 : ℤ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs <;> exact bandTerm_abs_le_one _
    _ = ((LargePairBoundary.clipped s (roughPool y X) a b X).card : ℤ) := by simp

/-- Formal integer endpoint packing bound via `LargePairBoundary.clipped_card_le`. -/
theorem endpointSum_abs_le_div {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (A y X : ℕ)
    (hv : ValidPairing s a b A y) :
    |endpointSum s a b y X| ≤ (X / A : ℤ) + ((X / 2) / A : ℤ) := by
  have h1 := endpointSum_abs_le_card s a b y X
  have h2 := LargePairBoundary.clipped_card_le (r := roughPool y X)
    hv.pos_A hv.ge_A (fun i hi => (hv.lt_pair i hi).le) hv.disjoint X
  exact h1.trans (by exact_mod_cast h2)

/-- Natural threshold `A_X = Nat.sqrt (X - 1) + 1`, matching `⌈√X⌉` for `X ≥ 1`. -/
def sqrtCeilNat (X : ℕ) : ℕ :=
  Nat.sqrt (X - 1) + 1

lemma sqrtCeilNat_pos (X : ℕ) : 0 < sqrtCeilNat X :=
  Nat.succ_pos _

lemma real_sqrt_le_sqrtCeilNat {X : ℕ} (hX : 1 ≤ X) :
    Real.sqrt (X : ℝ) ≤ (sqrtCeilNat X : ℝ) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : X ≤ (sqrtCeilNat X) ^ 2 := by
    have h := Nat.lt_succ_sqrt (X - 1)
    have hmul : X ≤ (Nat.sqrt (X - 1) + 1) * (Nat.sqrt (X - 1) + 1) := by
      have : X - 1 < (Nat.sqrt (X - 1) + 1) * (Nat.sqrt (X - 1) + 1) := h
      omega
    simpa [sqrtCeilNat, sq] using hmul
  exact_mod_cast hsq

/-- Formal `(3 / 2) * √X` bound on `endpointSum` (`psPack` written bound proved in Lean). -/
theorem endpointSum_abs_le_three_halves_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (y X : ℕ) (hX : 1 ≤ X) (hv : ValidPairing s a b (sqrtCeilNat X) y) :
    |(endpointSum s a b y X : ℝ)| ≤ (3 / 2 : ℝ) * Real.sqrt (X : ℝ) := by
  have hdiv : |(endpointSum s a b y X : ℝ)| ≤
      ((X / sqrtCeilNat X : ℕ) : ℝ) + (((X / 2) / sqrtCeilNat X : ℕ) : ℝ) := by
    have h1 : |(endpointSum s a b y X : ℝ)| ≤
        ((LargePairBoundary.clipped s (roughPool y X) a b X).card : ℝ) := by
      have hz := endpointSum_abs_le_card s a b y X
      have hr : ((|endpointSum s a b y X| : ℤ) : ℝ) ≤
          ((((LargePairBoundary.clipped s (roughPool y X) a b X).card : ℕ) : ℤ) : ℝ) :=
        Int.cast_le.mpr hz
      rwa [Int.cast_abs, Int.cast_natCast] at hr
    have h2 : ((LargePairBoundary.clipped s (roughPool y X) a b X).card : ℝ) ≤
        ((X / sqrtCeilNat X : ℕ) : ℝ) + (((X / 2) / sqrtCeilNat X : ℕ) : ℝ) := by
      have hn := LargePairBoundary.clipped_card_le (r := roughPool y X)
        hv.pos_A hv.ge_A (fun i hi => (hv.lt_pair i hi).le) hv.disjoint X
      have hr : ((LargePairBoundary.clipped s (roughPool y X) a b X).card : ℝ) ≤
          ((X / sqrtCeilNat X + (X / 2) / sqrtCeilNat X : ℕ) : ℝ) :=
        Nat.cast_le.mpr hn
      rwa [Nat.cast_add] at hr
    exact h1.trans h2
  set A : ℝ := (sqrtCeilNat X : ℝ)
  have hA_pos : (0 : ℝ) < A := by
    change (0 : ℝ) < (sqrtCeilNat X : ℝ)
    exact_mod_cast sqrtCeilNat_pos X
  have hsqrt_le_A : Real.sqrt (X : ℝ) ≤ A := real_sqrt_le_sqrtCeilNat hX
  have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hX)
  have hdiv1 : ((X / sqrtCeilNat X : ℕ) : ℝ) ≤ (X : ℝ) / A := by
    rw [le_div_iff₀ hA_pos]
    change ((X / sqrtCeilNat X : ℕ) : ℝ) * (sqrtCeilNat X : ℝ) ≤ (X : ℝ)
    exact_mod_cast Nat.div_mul_le_self X (sqrtCeilNat X)
  have hdiv2 : (((X / 2) / sqrtCeilNat X : ℕ) : ℝ) ≤ ((X : ℝ) / 2) / A := by
    rw [le_div_iff₀ hA_pos]
    change (((X / 2) / sqrtCeilNat X : ℕ) : ℝ) * (sqrtCeilNat X : ℝ) ≤ (X : ℝ) / 2
    have h1 : (((X / 2) / sqrtCeilNat X : ℕ) : ℝ) * (sqrtCeilNat X : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (X / 2) (sqrtCeilNat X)
    have h2 : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self X 2
    exact h1.trans h2
  have hx_eq : (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
    (Real.mul_self_sqrt (by positivity)).symm
  have hbound1 : (X : ℝ) / A ≤ Real.sqrt (X : ℝ) := by
    rw [div_le_iff₀ hA_pos]
    conv_lhs => rw [hx_eq]
    exact mul_le_mul_of_nonneg_left hsqrt_le_A hsqrt_pos.le
  have hbound2 : ((X : ℝ) / 2) / A ≤ Real.sqrt (X : ℝ) / 2 := by
    rw [div_div, mul_comm 2 A, ← div_div]
    exact div_le_div_of_nonneg_right hbound1 (by norm_num)
  linarith

/-! ## 3. Exact equivalence `psSurplus ↔ gap` (`SurplusCancellation ↔ BandCancellation`) -/

/-- The untwisted crystal-slab RH criterion (`V(X) = O_ε(X^{1/2 + ε})` for `X ≥ 1`). -/
def BandCancellation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℕ, 1 ≤ X → |(bandSum X : ℝ)| ≤ C * (X : ℝ) ^ ((1 / 2 : ℝ) + ε)

/-- The real-cutoff band cancellation criterion (`V_ℝ(x) = O_ε(x^{1/2 + ε})`). -/
def RealBandCancellation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, 1 ≤ x → |(realBandSum x : ℝ)| ≤ C * x ^ ((1 / 2 : ℝ) + ε)

/-- The remaining signed surplus criterion (`U_y(X) + L_y(X) = O_ε(X^{1/2 + ε})`). -/
def SurplusCancellation {ι : Type*} (s : ℕ → Finset ι) (a b : ℕ → ι → ℕ)
    (y : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℕ, 1 ≤ X → |(surplusSum (s X) (a X) (b X) (sqrtCeilNat X) (y X) X : ℝ)| ≤
      C * (X : ℝ) ^ ((1 / 2 : ℝ) + ε)

lemma real_sqrt_le_rpow_half_add {X : ℕ} (hX : 1 ≤ X) {ε : ℝ} (hε : 0 < ε) :
    Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

/-- `psSurplus ↔ gap` in Lean: for ANY prime cutoff sequence `y(X)` and ANY valid
disjoint opposite-sign large-label pairing family, `SurplusCancellation ↔ BandCancellation`. -/
theorem surplus_cancellation_iff_band_cancellation {ι : Type*} [DecidableEq ι]
    (s : ℕ → Finset ι) (a b : ℕ → ι → ℕ) (y : ℕ → ℕ)
    (hv : ∀ X : ℕ, 1 ≤ X → ValidPairing (s X) (a X) (b X) (sqrtCeilNat X) (y X)) :
    SurplusCancellation s a b y ↔ BandCancellation := by
  constructor
  · intro hS ε hε
    obtain ⟨C, hC0, hC⟩ := hS ε hε
    refine ⟨C + 3 / 2, by linarith, fun X hX => ?_⟩
    have hdecomp : (bandSum X : ℝ) =
        (endpointSum (s X) (a X) (b X) (y X) X : ℝ) +
          (surplusSum (s X) (a X) (b X) (sqrtCeilNat X) (y X) X : ℝ) := by
      exact_mod_cast bandSum_eq_endpoint_add_surplus (s X) (a X) (b X)
        (sqrtCeilNat X) (y X) X (hv X hX)
    have hE := endpointSum_abs_le_three_halves_sqrt (s X) (a X) (b X) (y X) X hX (hv X hX)
    have hpow := real_sqrt_le_rpow_half_add hX hε
    have hE' : |(endpointSum (s X) (a X) (b X) (y X) X : ℝ)| ≤
        (3 / 2 : ℝ) * (X : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
      hE.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
    have hSur := hC X hX
    have htri : |(bandSum X : ℝ)| ≤
        |(endpointSum (s X) (a X) (b X) (y X) X : ℝ)| +
          |(surplusSum (s X) (a X) (b X) (sqrtCeilNat X) (y X) X : ℝ)| := by
      rw [hdecomp]; exact abs_add_le _ _
    linarith
  · intro hB ε hε
    obtain ⟨C, hC0, hC⟩ := hB ε hε
    refine ⟨C + 3 / 2, by linarith, fun X hX => ?_⟩
    have hdecomp : (surplusSum (s X) (a X) (b X) (sqrtCeilNat X) (y X) X : ℝ) =
        (bandSum X : ℝ) - (endpointSum (s X) (a X) (b X) (y X) X : ℝ) := by
      have h := bandSum_eq_endpoint_add_surplus (s X) (a X) (b X)
        (sqrtCeilNat X) (y X) X (hv X hX)
      have hreal : (bandSum X : ℝ) = (endpointSum (s X) (a X) (b X) (y X) X : ℝ) +
          (surplusSum (s X) (a X) (b X) (sqrtCeilNat X) (y X) X : ℝ) := by exact_mod_cast h
      linarith
    have hE := endpointSum_abs_le_three_halves_sqrt (s X) (a X) (b X) (y X) X hX (hv X hX)
    have hpow := real_sqrt_le_rpow_half_add hX hε
    have hE' : |(endpointSum (s X) (a X) (b X) (y X) X : ℝ)| ≤
        (3 / 2 : ℝ) * (X : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
      hE.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
    have hBand := hC X hX
    have htri : |(surplusSum (s X) (a X) (b X) (sqrtCeilNat X) (y X) X : ℝ)| ≤
        |(bandSum X : ℝ)| + |(endpointSum (s X) (a X) (b X) (y X) X : ℝ)| := by
      rw [hdecomp]; exact abs_sub _ _
    linarith

/-- Equivalence between integer-cutoff and real-cutoff dyadic band cancellation. -/
theorem realBandCancellation_iff_bandCancellation :
    RealBandCancellation ↔ BandCancellation := by
  constructor
  · intro hR ε hε
    obtain ⟨C, hC0, hC⟩ := hR ε hε
    refine ⟨C, hC0, fun X hX => ?_⟩
    have hfloor := realBandSum_eq_bandSum (X : ℝ) (by positivity)
    rw [Nat.floor_natCast] at hfloor
    rw [← hfloor]
    exact hC (X : ℝ) (by exact_mod_cast hX)
  · intro hB ε hε
    obtain ⟨C, hC0, hC⟩ := hB ε hε
    refine ⟨C, hC0, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := by linarith
    rw [realBandSum_eq_bandSum x hx0]
    have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
    have hbound := hC ⌊x⌋₊ hfl1
    have hfl_le : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
    have hrpow : ((⌊x⌋₊ : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤ x ^ ((1 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow (by positivity) hfl_le (by linarith)
    exact hbound.trans (mul_le_mul_of_nonneg_left hrpow hC0)

/-! ## 4. Formal square-shell cutoff averaging reduction (`BRIDGE_AUDIT.md`) -/

/-- Exact one-step update of `bandSum`: at most `1` in magnitude. -/
theorem bandSum_succ_sub_abs_le_one (k : ℕ) :
    |bandSum (k + 1) - bandSum k| ≤ 1 := by
  unfold bandSum
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hk1 : (m + m + 1) / 2 = m := by omega
    have hk0 : (m + m) / 2 = m := by omega
    rw [hk1, hk0]
    have hinsert : Finset.Ioc m (m + m + 1) = insert (m + m + 1) (Finset.Ioc m (m + m)) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : m + m + 1 ∉ Finset.Ioc m (m + m) := by simp
    rw [hinsert, Finset.sum_insert hnot]
    have : bandTerm (m + m + 1) + ∑ n ∈ Finset.Ioc m (m + m), bandTerm n -
        ∑ n ∈ Finset.Ioc m (m + m), bandTerm n = bandTerm (m + m + 1) := by ring
    rw [this]
    exact bandTerm_abs_le_one _
  · have hk1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hk0 : (2 * m + 1) / 2 = m := by omega
    rw [hk1, hk0]
    have hsplit_hi : Finset.Ioc (m + 1) (2 * m + 1 + 1) =
        insert (2 * m + 2) (Finset.Ioc (m + 1) (2 * m + 1)) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot_hi : 2 * m + 2 ∉ Finset.Ioc (m + 1) (2 * m + 1) := by simp
    have hsplit_lo : Finset.Ioc m (2 * m + 1) =
        insert (m + 1) (Finset.Ioc (m + 1) (2 * m + 1)) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot_lo : m + 1 ∉ Finset.Ioc (m + 1) (2 * m + 1) := by simp
    have hzero : bandTerm (2 * m + 2) = 0 := by
      unfold bandTerm
      have hnc : ¬ Nat.Coprime (2 * m + 2) 6 := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd : 2 ∣ Nat.gcd (2 * m + 2) 6 := Nat.dvd_gcd ⟨m + 1, by ring⟩ ⟨3, by ring⟩
        intro h1; rw [h1] at hd; omega
      simp [hnc]
    have h2 : 2 * m + 1 + 1 = 2 * m + 2 := by ring
    rw [h2, hsplit_hi, Finset.sum_insert hnot_hi, hzero, zero_add,
      hsplit_lo, Finset.sum_insert hnot_lo]
    have hsub : (∑ n ∈ Finset.Ioc (m + 1) (2 * m + 1), bandTerm n) -
        (bandTerm (m + 1) + ∑ n ∈ Finset.Ioc (m + 1) (2 * m + 1), bandTerm n) =
        -bandTerm (m + 1) := by ring
    rw [hsub, abs_neg]
    exact bandTerm_abs_le_one _

/-- Multi-step Lipschitz bound `|bandSum t - bandSum u| ≤ t - u` for `u ≤ t`. -/
theorem bandSum_sub_abs_le {u t : ℕ} (hut : u ≤ t) :
    |bandSum t - bandSum u| ≤ (t : ℤ) - (u : ℤ) := by
  induction t, hut using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
      have htri : |bandSum (k + 1) - bandSum u| ≤
          |bandSum (k + 1) - bandSum k| + |bandSum k - bandSum u| := by
        have : bandSum (k + 1) - bandSum u =
            (bandSum (k + 1) - bandSum k) + (bandSum k - bandSum u) := by ring
        rw [this]; exact abs_add_le _ _
      have h1 := bandSum_succ_sub_abs_le_one k
      omega

/-- Exact square-shell mean `(1 / (2B + 1)) ∑_{B² ≤ u < (B+1)²} V(u)`. -/
def shellMean (B : ℕ) : ℝ :=
  (∑ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2), (bandSum u : ℝ)) / (2 * (B : ℝ) + 1)

lemma shell_card (B : ℕ) : (Finset.Ico (B ^ 2) ((B + 1) ^ 2)).card = 2 * B + 1 := by
  rw [Nat.card_Ico]
  have hsq : (B + 1) ^ 2 = B ^ 2 + (2 * B + 1) := by ring
  omega

private lemma sum_range_succ_mul_two (a : ℕ) :
    2 * ∑ k ∈ Finset.range a, (k + 1) = a * (a + 1) := by
  induction a with
  | zero => simp
  | succ m ihm =>
      rw [Finset.sum_range_succ, mul_add, ihm]
      ring

private lemma bandSum_sub_cast_le_real {u t : ℕ} (hut : u ≤ t) :
    |(bandSum t : ℝ) - (bandSum u : ℝ)| ≤ ((t - u : ℕ) : ℝ) := by
  have h1z : |bandSum t - bandSum u| ≤ (t : ℤ) - (u : ℤ) := bandSum_sub_abs_le hut
  have h1r : |(bandSum t : ℝ) - (bandSum u : ℝ)| ≤ (t : ℝ) - (u : ℝ) := by exact_mod_cast h1z
  have hsub : (t : ℝ) - (u : ℝ) = ((t - u : ℕ) : ℝ) := by rw [Nat.cast_sub hut]
  exact h1r.trans_eq hsub

/-- Every cutoff `t` on the square shell `B² ≤ t < (B+1)²` is within `B` of the shell mean. -/
theorem square_shell_mean_diff_le {B t : ℕ} (_hB : 1 ≤ B) (hlo : B ^ 2 ≤ t)
    (hhi : t < (B + 1) ^ 2) :
    |(bandSum t : ℝ) - shellMean B| ≤ (B : ℝ) := by
  have hw_pos : (0 : ℝ) < 2 * (B : ℝ) + 1 := by positivity
  unfold shellMean
  have hcard : ((Finset.Ico (B ^ 2) ((B + 1) ^ 2)).card : ℝ) = 2 * (B : ℝ) + 1 := by
    exact_mod_cast shell_card B
  have hrew : (bandSum t : ℝ) -
      (∑ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2), (bandSum u : ℝ)) / (2 * (B : ℝ) + 1) =
      (∑ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2), ((bandSum t : ℝ) - (bandSum u : ℝ))) /
        (2 * (B : ℝ) + 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, sub_div]
    field_simp
  rw [hrew, abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
  have hsum_abs :
      |∑ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2), ((bandSum t : ℝ) - (bandSum u : ℝ))| ≤
        ∑ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2), |(bandSum t : ℝ) - (bandSum u : ℝ)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hdist_sum :
      ∑ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2), |(bandSum t : ℝ) - (bandSum u : ℝ)| ≤
        (B : ℝ) * (2 * (B : ℝ) + 1) := by
    have hsplit : Finset.Ico (B ^ 2) ((B + 1) ^ 2) =
        Finset.Ico (B ^ 2) t ∪ Finset.Ico t ((B + 1) ^ 2) :=
      (Finset.Ico_union_Ico_eq_Ico hlo hhi.le).symm
    have hdisj : Disjoint (Finset.Ico (B ^ 2) t) (Finset.Ico t ((B + 1) ^ 2)) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hsplit, Finset.sum_union hdisj]
    set a : ℕ := t - B ^ 2
    set c : ℕ := (B + 1) ^ 2 - 1 - t
    have hac : a + c = 2 * B := by
      have : (B + 1) ^ 2 = B ^ 2 + 2 * B + 1 := by ring
      omega
    have hleft_sum : ∑ u ∈ Finset.Ico (B ^ 2) t, |(bandSum t : ℝ) - (bandSum u : ℝ)| ≤
        (a : ℝ) * ((a : ℝ) + 1) / 2 := by
      have h1 : ∑ u ∈ Finset.Ico (B ^ 2) t, |(bandSum t : ℝ) - (bandSum u : ℝ)| ≤
          ∑ u ∈ Finset.Ico (B ^ 2) t, ((t - u : ℕ) : ℝ) :=
        Finset.sum_le_sum fun u hu => bandSum_sub_cast_le_real (Finset.mem_Ico.mp hu).2.le
      have hbij : ∑ u ∈ Finset.Ico (B ^ 2) t, ((t - u : ℕ) : ℝ) =
          ∑ k ∈ Finset.range a, ((k + 1 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun u _ => t - u - 1) ?_ ?_ ?_ ?_
        · intro u hu; have := Finset.mem_Ico.mp hu; exact Finset.mem_range.mpr (by omega)
        · intro u hu v hv heq
          have := Finset.mem_Ico.mp hu; have := Finset.mem_Ico.mp hv; omega
        · intro k hk; have := Finset.mem_range.mp hk
          refine ⟨t - (k + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro u hu; have := Finset.mem_Ico.mp hu; congr 1; omega
      have htri_r : ∑ k ∈ Finset.range a, ((k + 1 : ℕ) : ℝ) = (a : ℝ) * ((a : ℝ) + 1) / 2 := by
        have hnat_r : ((∑ k ∈ Finset.range a, (k + 1) : ℕ) : ℝ) * 2 =
            ((a * (a + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by simpa [mul_comm] using sum_range_succ_mul_two a)
        push_cast at hnat_r ⊢
        linarith
      exact h1.trans (by rw [hbij, htri_r])
    have hright_sum : ∑ u ∈ Finset.Ico t ((B + 1) ^ 2), |(bandSum t : ℝ) - (bandSum u : ℝ)| ≤
        (c : ℝ) * ((c : ℝ) + 1) / 2 := by
      have h1 : ∑ u ∈ Finset.Ico t ((B + 1) ^ 2), |(bandSum t : ℝ) - (bandSum u : ℝ)| ≤
          ∑ u ∈ Finset.Ico t ((B + 1) ^ 2), ((u - t : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [abs_sub_comm]
        exact bandSum_sub_cast_le_real (Finset.mem_Ico.mp hu).1
      have hbij : ∑ u ∈ Finset.Ico t ((B + 1) ^ 2), ((u - t : ℕ) : ℝ) =
          ∑ k ∈ Finset.range (c + 1), (k : ℝ) := by
        refine Finset.sum_bij (fun u _ => u - t) ?_ ?_ ?_ ?_
        · intro u hu; have := Finset.mem_Ico.mp hu; exact Finset.mem_range.mpr (by omega)
        · intro u hu v hv heq
          have := Finset.mem_Ico.mp hu; have := Finset.mem_Ico.mp hv; omega
        · intro k hk; have := Finset.mem_range.mp hk
          refine ⟨t + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      have htri_r : ∑ k ∈ Finset.range (c + 1), (k : ℝ) = (c : ℝ) * ((c : ℝ) + 1) / 2 := by
        have hmul2 : (∑ k ∈ Finset.range (c + 1), k) * 2 = c * (c + 1) := by
          induction c with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, add_mul, ihm]; ring
        have hnat_r : ((∑ k ∈ Finset.range (c + 1), k : ℕ) : ℝ) * 2 =
            ((c * (c + 1) : ℕ) : ℝ) := by exact_mod_cast hmul2
        push_cast at hnat_r ⊢
        linarith
      exact h1.trans (by rw [hbij, htri_r])
    have halg : (a : ℝ) * ((a : ℝ) + 1) / 2 + (c : ℝ) * ((c : ℝ) + 1) / 2 ≤
        (B : ℝ) * (2 * (B : ℝ) + 1) := by
      have hac_r : (a : ℝ) + (c : ℝ) = 2 * (B : ℝ) := by exact_mod_cast hac
      nlinarith [show (0 : ℝ) ≤ (a : ℝ) from by positivity, show (0 : ℝ) ≤ (c : ℝ) from by positivity]
    linarith
  exact hsum_abs.trans hdist_sum

/-- Averaged square-shell growth criterion (`bar_V_B = O_ε(B^{1 + 2ε})`). -/
def ShellMeanCancellation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : ℕ, 1 ≤ B → |shellMean B| ≤ C * (B : ℝ) ^ ((1 : ℝ) + 2 * ε)

/-- Equivalence between dyadic band cancellation and averaged square-shell cancellation. -/
theorem band_cancellation_iff_shell_mean :
    BandCancellation ↔ ShellMeanCancellation := by
  constructor
  · intro hB ε hε
    obtain ⟨C, hC0, hC⟩ := hB ε hε
    refine ⟨C * (2 : ℝ) ^ ((1 : ℝ) + 2 * ε), by positivity, fun B hB1 => ?_⟩
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have hw_pos : (0 : ℝ) < 2 * (B : ℝ) + 1 := by positivity
    unfold shellMean
    rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    have hsum :
        |∑ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2), (bandSum u : ℝ)| ≤
          ∑ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2), |(bandSum u : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2),
        |(bandSum u : ℝ)| ≤ C * (2 * (B : ℝ)) ^ ((1 : ℝ) + 2 * ε) := by
      intro u hu
      have hu_b := Finset.mem_Ico.mp hu
      have hu1 : 1 ≤ u := le_trans (by nlinarith) hu_b.1
      have hbu := hC u hu1
      have hu_lt : (u : ℝ) ≤ (2 * (B : ℝ)) ^ (2 : ℕ) := by
        have hlt_nat : u ≤ (2 * B) ^ 2 := by nlinarith [hu_b.2, hB1]
        exact_mod_cast hlt_nat
      have hpow_le : (u : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤ ((2 * (B : ℝ)) ^ (2 : ℕ)) ^ ((1 / 2 : ℝ) + ε) :=
        Real.rpow_le_rpow (by positivity) hu_lt (by linarith)
      have hpow_simp : ((2 * (B : ℝ)) ^ (2 : ℕ)) ^ ((1 / 2 : ℝ) + ε) =
          (2 * (B : ℝ)) ^ ((1 : ℝ) + 2 * ε) := by
        rw [← Real.rpow_natCast (2 * (B : ℝ)) 2, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      exact hbu.trans (by rw [hpow_simp] at hpow_le; exact mul_le_mul_of_nonneg_left hpow_le hC0)
    have hsum2 : ∑ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2), |(bandSum u : ℝ)| ≤
        ((2 * B + 1 : ℕ) : ℝ) * (C * (2 * (B : ℝ)) ^ ((1 : ℝ) + 2 * ε)) := by
      have hc := Finset.sum_le_sum hterm
      simpa [shell_card B] using hc
    have hmul_pow : (2 * (B : ℝ)) ^ ((1 : ℝ) + 2 * ε) =
        (2 : ℝ) ^ ((1 : ℝ) + 2 * ε) * (B : ℝ) ^ ((1 : ℝ) + 2 * ε) :=
      Real.mul_rpow (by norm_num) hB_pos.le
    calc
      |∑ u ∈ Finset.Ico (B ^ 2) ((B + 1) ^ 2), (bandSum u : ℝ)|
          ≤ ((2 * B + 1 : ℕ) : ℝ) * (C * (2 * (B : ℝ)) ^ ((1 : ℝ) + 2 * ε)) :=
            hsum.trans hsum2
      _ = (C * (2 : ℝ) ^ ((1 : ℝ) + 2 * ε) * (B : ℝ) ^ ((1 : ℝ) + 2 * ε)) *
            (2 * (B : ℝ) + 1) := by
          rw [hmul_pow]; push_cast; ring
  · intro hS ε hε
    obtain ⟨C, hC0, hC⟩ := hS ε hε
    refine ⟨C + 1, by linarith, fun X hX => ?_⟩
    set B : ℕ := Nat.sqrt X
    have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hsq : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
      have h0' : Nat.sqrt X = 0 := h0
      rw [h0'] at hsq
      omega)
    have hlo : B ^ 2 ≤ X := by simpa [sq] using Nat.sqrt_le X
    have hhi : X < (B + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt X
    have hdiff := square_shell_mean_diff_le hB1 hlo hhi
    have hm := hC B hB1
    have hB_le_sqrt : (B : ℝ) ≤ Real.sqrt (X : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hlo)
    have hB_pow : (B : ℝ) ^ ((1 : ℝ) + 2 * ε) ≤ (X : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
      have h1 : (B : ℝ) ^ ((1 : ℝ) + 2 * ε) ≤ (Real.sqrt (X : ℝ)) ^ ((1 : ℝ) + 2 * ε) :=
        Real.rpow_le_rpow (by positivity) hB_le_sqrt (by linarith)
      have h2 : (Real.sqrt (X : ℝ)) ^ ((1 : ℝ) + 2 * ε) = (X : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      exact h1.trans_eq h2
    have hB_grow : (B : ℝ) ≤ (X : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
      hB_le_sqrt.trans (real_sqrt_le_rpow_half_add hX hε)
    have htri : |(bandSum X : ℝ)| ≤ |(bandSum X : ℝ) - shellMean B| + |shellMean B| := by
      simpa using abs_add_le ((bandSum X : ℝ) - shellMean B) (shellMean B)
    have hm' : |shellMean B| ≤ C * (X : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
      hm.trans (mul_le_mul_of_nonneg_left hB_pow hC0)
    linarith

#print axioms realBandSum_eq_bandSum
#print axioms bandSum_eq_endpoint_add_surplus
#print axioms endpointSum_abs_le_three_halves_sqrt
#print axioms surplus_cancellation_iff_band_cancellation
#print axioms realBandCancellation_iff_bandCancellation
#print axioms square_shell_mean_diff_le
#print axioms band_cancellation_iff_shell_mean

end EndpointSurplusBound
