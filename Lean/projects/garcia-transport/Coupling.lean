import Transport
namespace AtlasPairs
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

def primeBand (N : ℕ) := (denominatorBand N).filter Nat.Prime
def otherBand (N : ℕ) := denominatorBand N \ primeBand N
def otherSum (N : ℕ) : ℝ := ∑ q ∈ otherBand N, (μ q : ℝ)

theorem prime_split (N : ℕ) :
    bandSum N = otherSum N - (primeBand N).card := by
  have h : primeBand N ⊆ denominatorBand N := filter_subset _ _
  unfold bandSum otherSum otherBand
  conv_lhs => rw [← sum_sdiff h]
  have e : (∑ q ∈ primeBand N, (μ q : ℝ)) = ∑ _q ∈ primeBand N, (-1 : ℝ) := by
    apply sum_congr rfl
    intro q hq
    simp [moebius_apply_prime (mem_filter.mp hq).2]
  rw [e, sum_const, nsmul_eq_mul]
  ring

theorem prime_high {N Y p q : ℕ} (hy : 2*Y ≤ N)
    (hp : p ∈ primeBand N) (hq : q ∈ denominatorBand N) (hne : p ≠ q) :
    (min p q, max p q) ∈ highPairs N Y := by
  obtain ⟨hb,hpr⟩ := mem_filter.mp hp
  have pb := hb
  have qb := hq
  simp only [denominatorBand, mem_filter, mem_Icc] at pb qb
  have nd : ¬p ∣ q := by
    rintro ⟨k,hk⟩
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp_all

    have := Nat.mul_le_mul_left p hk2
    omega
  have hg : p.gcd q = 1 := hpr.coprime_iff_not_dvd.mpr nd
  rcases lt_or_gt_of_ne hne with h|h
  · simp only [highPairs, mem_filter, mem_product, min_eq_left h.le, max_eq_right h.le,
      hg, Nat.div_one]
    exact ⟨⟨hb,hq⟩,h,by omega⟩
  · simp only [highPairs, mem_filter, mem_product, min_eq_right h.le, max_eq_left h.le,
      Nat.gcd_comm q p, hg, Nat.div_one]
    exact ⟨⟨hq,hb⟩,h,by omega⟩

def mixedSet (N : ℕ) := primeBand N ×ˢ otherBand N
def orderedPair (z : ℕ × ℕ) := (min z.1 z.2, max z.1 z.2)
def mixedHigh (N : ℕ) := (mixedSet N).image orderedPair

theorem mixed_subset {N Y : ℕ} (hy : 2*Y ≤ N) : mixedHigh N ⊆ highPairs N Y := by
  intro x hx
  obtain ⟨⟨p,q⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hz
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hq
  exact prime_high hy hp hb (fun e => hn (e ▸ hp))

theorem mixed_injective (N : ℕ) : Set.InjOn orderedPair ↑(mixedSet N) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd e
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  have h : a ≠ d := fun eq => (mem_sdiff.mp hd).2 (eq ▸ ha)
  simp only [orderedPair, Prod.mk.injEq] at e ⊢
  omega

theorem mixed_exact (N : ℕ) :
    (∑ z ∈ mixedHigh N, pairWeight z) = -2 * (primeBand N).card * otherSum N := by
  unfold mixedHigh
  rw [sum_image (mixed_injective N)]
  unfold mixedSet
  rw [sum_product]
  have e (p : ℕ) (hp : p ∈ primeBand N) (q : ℕ) :
      pairWeight (orderedPair (p,q)) = -2 * (μ q : ℝ) := by
    have h := moebius_apply_prime (mem_filter.mp hp).2
    rcases le_total p q with hl|hl
    · simp only [pairWeight, orderedPair, min_eq_left hl, max_eq_right hl, h]
      push_cast
      ring
    · simp only [pairWeight, orderedPair, min_eq_right hl, max_eq_left hl, h]
      push_cast
      ring
  calc
    _ = ∑ _p ∈ primeBand N, -2 * otherSum N := by
      apply sum_congr rfl
      intro p hp
      unfold otherSum
      rw [mul_sum]
      exact sum_congr rfl fun q _ => e p hp q
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem signed_coupling {N Y : ℕ} (hy : 2*Y ≤ N) :
    (∑ z ∈ highPairs N Y \ mixedHigh N, pairWeight z) +
      (∑ z ∈ actualPairs N Y, pairWeight z) + bandDiagonal N =
    otherSum N ^ 2 + ((primeBand N).card : ℝ)^2 := by
  have e := cube_root_balance_identity N Y
  rw [prime_split, ← sum_sdiff (mixed_subset hy), mixed_exact] at e
  linarith

theorem coupling_gap (N : ℕ) :
    otherSum N ^ 2 + ((primeBand N).card : ℝ)^2 +
      (∑ z ∈ mixedHigh N, pairWeight z) = bandSum N ^ 2 := by
  rw [mixed_exact, prime_split]
  ring

def primePairs (N : ℕ) := (primeBand N ×ˢ primeBand N).filter fun z => z.1 < z.2

theorem primePairs_high {N Y : ℕ} (hy : 2*Y ≤ N) :
    primePairs N ⊆ highPairs N Y := by
  rintro ⟨p,q⟩ h
  obtain ⟨hpq,hl⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have lt : p < q := hl
  simpa only [min_eq_left lt.le, max_eq_right lt.le] using
    prime_high hy hp (mem_filter.mp hq).1 lt.ne

theorem primePairs_weight (N : ℕ) :
    (∑ z ∈ primePairs N, pairWeight z) =
    ((primeBand N).card : ℝ) * ((primeBand N).card - (1 : ℝ)) := by
  let P := primeBand N
  let R := (P ×ˢ P).filter fun z => z.2 < z.1
  have e : (primePairs N).card = R.card := by
    refine card_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hm,hlt⟩ := mem_filter.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hlt⟩
    · intro z hz
      obtain ⟨hm,hlt⟩ := mem_filter.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hlt⟩
    · simp
    · simp
  have dis : Disjoint (primePairs N) R := by
    rw [disjoint_left]
    exact fun _ ha hb => (not_lt_of_ge (mem_filter.mp ha).2.le) (mem_filter.mp hb).2
  have union : (primePairs N ∪ R) ∪ P.diag = P ×ˢ P := by
    ext z
    simp only [primePairs, R, P, mem_union, mem_filter, mem_product, mem_diag]
    by_cases h : z.1 = z.2
    · simp [h]
    · rcases lt_or_gt_of_ne h with l|l <;> simp [l, h, l.not_gt]
  have dd : Disjoint (primePairs N ∪ R) P.diag := by
    rw [disjoint_left]
    intro z hz hh
    have he := (mem_diag.mp hh).2
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).2.ne he
    · exact (mem_filter.mp h).2.ne he.symm
  have cn := card_union_of_disjoint dd
  rw [union, card_product, card_union_of_disjoint dis, ← e] at cn
  have dc : P.diag.card = P.card := by
    refine card_bij' (fun z _ => z.1) (fun a _ => (a,a)) ?_ ?_ ?_ ?_
    · exact fun _ h => (mem_diag.mp h).1
    · exact fun _ h => mem_diag.mpr ⟨h,rfl⟩
    · exact fun _ h => Prod.ext rfl (mem_diag.mp h).2
    · exact fun _ _ => rfl
  rw [dc] at cn
  have cr : (P.card : ℝ) * P.card =
      ((primePairs N).card : ℝ) + (primePairs N).card + P.card := by exact_mod_cast cn
  have h : (∑ z ∈ primePairs N, pairWeight z) = ∑ _z ∈ primePairs N, (2:ℝ) := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz).1
    simp [pairWeight, moebius_apply_prime (mem_filter.mp ha).2,
      moebius_apply_prime (mem_filter.mp hb).2]
  rw [h,sum_const,nsmul_eq_mul]
  unfold P at cr
  linarith

/-- All mixed pairs pay for the entire positive prime block under a linear test. -/
theorem prime_block_paid {N : ℕ} (hp : 0 < (primeBand N).card) :
    ((primeBand N).card : ℝ) * ((primeBand N).card - (1 : ℝ)) +
        (∑ z ∈ mixedHigh N, pairWeight z) ≤ 0 ↔
    ((primeBand N).card : ℝ) - 1 ≤ 2 * otherSum N := by
  rw [mixed_exact]
  have h : (0 : ℝ) < (primeBand N).card := by exact_mod_cast hp
  conv_rhs => rw [← mul_le_mul_iff_right₀ h]
  constructor <;> intro he <;> linarith

/-- A quantitative test on the mixed term, with no analytic input. -/
theorem mixed_budget_iff {N : ℕ} (hp : 0 < (primeBand N).card) (D : ℝ) :
    |(∑ z ∈ mixedHigh N, pairWeight z) + 2 * ((primeBand N).card : ℝ)^2| ≤
       2 * (primeBand N).card * D ↔ |bandSum N| ≤ D := by
  have h : (0 : ℝ) < (primeBand N).card := by exact_mod_cast hp
  have e : (∑ z ∈ mixedHigh N, pairWeight z) + 2 * ((primeBand N).card : ℝ)^2 =
      -(2 * ((primeBand N).card : ℝ)) * bandSum N := by
    rw [mixed_exact, prime_split]
    ring
  have h2 : 0 < 2 * ((primeBand N).card : ℝ) := by positivity
  rw [e, abs_mul, abs_neg, abs_of_pos h2, mul_le_mul_iff_right₀ h2]

end
end AtlasPairs




