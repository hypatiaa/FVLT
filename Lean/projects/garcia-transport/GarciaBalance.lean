import DenominatorPairs

namespace AtlasPairs

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- The actual upper-half denominator band, including the zero Möbius weights. -/
def denominatorBand (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun q => N < 2 * q ∧ q.Coprime 6)

/-- The real-to-natural endpoint convention used by the crystal-slab sum. -/
theorem denominatorBand_eq_floor (N : ℕ) :
    denominatorBand N =
      (Ioc ⌊(N : ℝ) / 2⌋₊ ⌊(N : ℝ)⌋₊).filter (fun q => q.Coprime 6) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Nat.floor_div_natCast]
  ext q
  simp only [denominatorBand, mem_filter, mem_Icc, mem_Ioc, Nat.floor_natCast]
  omega

def bandSum (N : ℕ) : ℝ := ∑ q ∈ denominatorBand N, (μ q : ℝ)

def bandDiagonal (N : ℕ) : ℝ := ∑ q ∈ denominatorBand N, (μ q : ℝ) ^ 2

def pairWeight (z : ℕ × ℕ) : ℝ := 2 * (μ z.1 : ℝ) * (μ z.2 : ℝ)

def highPairs (N Y : ℕ) : Finset (ℕ × ℕ) :=
  ((denominatorBand N) ×ˢ (denominatorBand N)).filter fun (q,r) =>
    q < r ∧ Y < r / q.gcd r

theorem cube_root_balance_identity (N Y : ℕ) :
    bandSum N ^ 2 = bandDiagonal N +
      (∑ z ∈ actualPairs N Y, pairWeight z) +
      (∑ z ∈ highPairs N Y, pairWeight z) := by
  classical
  let s := denominatorBand N
  let w (z : ℕ × ℕ) : ℝ := (μ z.1 : ℝ) * (μ z.2 : ℝ)
  let ltPairs := (s ×ˢ s).filter fun z => z.1 < z.2
  let gePairs := (s ×ˢ s).filter fun z => ¬ z.1 < z.2
  let gtPairs := (s ×ˢ s).filter fun z => z.2 < z.1
  let eqPairs := (s ×ˢ s).filter fun z => z.1 = z.2
  have lt_ge : ltPairs ∪ gePairs = s ×ˢ s := by
    ext z
    simp only [ltPairs, gePairs, mem_union, mem_filter]
    tauto
  have lt_ge_dis : Disjoint ltPairs gePairs := by
    rw [disjoint_left]
    simp only [ltPairs, gePairs, mem_filter]
    exact fun _ a b => b.2 a.2
  have gt_eq : gtPairs ∪ eqPairs = gePairs := by
    ext z
    simp only [gtPairs, eqPairs, gePairs, mem_union, mem_filter]
    have ord : z.2 < z.1 ∨ z.1 = z.2 ↔ ¬ z.1 < z.2 := by omega
    tauto
  have gt_eq_dis : Disjoint gtPairs eqPairs := by
    rw [disjoint_left]
    simp only [gtPairs, eqPairs, mem_filter]
    intro z a b
    exact (ne_of_gt a.2) b.2
  have swapped : ∑ z ∈ gtPairs, w z = ∑ z ∈ ltPairs, w z := by
    refine sum_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_filter, mem_product] at hz ⊢
      exact ⟨⟨hz.1.2,hz.1.1⟩,hz.2⟩
    · intro z hz
      rw [mem_filter, mem_product] at hz ⊢
      exact ⟨⟨hz.1.2,hz.1.1⟩,hz.2⟩
    · simp
    · simp
    · intro z _
      exact mul_comm _ _
  have diagonal : ∑ z ∈ eqPairs, w z = bandDiagonal N := by
    unfold bandDiagonal
    change ∑ z ∈ eqPairs, w z = ∑ q ∈ s, (μ q : ℝ)^2
    refine sum_bij' (fun z _ => z.1) (fun q _ => (q, q)) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_filter, mem_product] at hz
      exact hz.1.1
    · intro q hq
      rw [mem_filter, mem_product]
      exact ⟨⟨hq,hq⟩,rfl⟩
    · intro z hz
      exact Prod.ext rfl (mem_filter.mp hz).2
    · simp
    · intro z hz
      dsimp [w]
      rw [(mem_filter.mp hz).2, pow_two]
  have split : actualPairs N Y ∪ highPairs N Y = ltPairs := by
    ext z
    obtain ⟨q,r⟩ := z
    simp only [actualPairs, highPairs, ltPairs, s, denominatorBand, mem_union, mem_filter,
      mem_product, mem_Icc, Nat.coprime_mul_iff_left]
    have height : Y < r / q.gcd r ↔ ¬ r / q.gcd r ≤ Y := by omega
    rw [height]
    by_cases h : r / q.gcd r ≤ Y <;>
      simp only [h, not_true_eq_false, not_false_eq_true, and_false, and_true, or_false, false_or]
    all_goals omega
  have split_dis : Disjoint (actualPairs N Y) (highPairs N Y) := by
    rw [disjoint_left]
    simp only [actualPairs, highPairs, mem_filter]
    intro z h₁ h₂
    exact (not_lt_of_ge h₁.2.2.2.2) h₂.2.2
  have full : bandSum N ^ 2 = ∑ z ∈ s ×ˢ s, w z := by
    rw [Finset.sum_product, pow_two]
    simp only [bandSum, s, w, mul_sum, sum_mul]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_comm _ _))
  have twice : 2 * (∑ z ∈ ltPairs, w z) = ∑ z ∈ ltPairs, pairWeight z := by
    rw [mul_sum]
    simp only [w, pairWeight, mul_assoc]
  rw [full, ← lt_ge, sum_union lt_ge_dis, ← gt_eq, sum_union gt_eq_dis, swapped, diagonal]
  rw [← add_assoc, ← two_mul, twice, ← split, sum_union split_dis]
  ring

theorem bandDiagonal_bounds (N : ℕ) : 0 ≤ bandDiagonal N ∧ bandDiagonal N ≤ (N : ℝ) := by
  constructor
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · calc
      bandDiagonal N ≤ ∑ _q ∈ denominatorBand N, (1 : ℝ) := by
        apply sum_le_sum
        intro q _
        have h : |(μ q : ℝ)| ≤ 1 := by
          exact_mod_cast (show |μ q| ≤ 1 from abs_moebius_le_one)
        nlinarith [abs_mul_abs_self (μ q : ℝ), abs_nonneg (μ q : ℝ)]
      _ ≤ N := by
        simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
        exact (card_filter_le _ _).trans (by simp)

/-- The exact two-sided imbalance is dominated by the band square and the low-pair error. -/
theorem balance_bound_from_band_square (N Y : ℕ) :
    |(∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y| ≤
      bandSum N ^ 2 + N +
        |(∑ z ∈ actualPairs N Y, pairWeight z) - (N : ℝ) * pairCoefficient Y| := by
  have id := cube_root_balance_identity N Y
  have d := bandDiagonal_bounds N
  rw [show (∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y =
       bandSum N ^ 2 - bandDiagonal N -
       ((∑ z ∈ actualPairs N Y, pairWeight z) - (N : ℝ) * pairCoefficient Y) by linarith]
  let loss := (∑ z ∈ actualPairs N Y, pairWeight z) - (N : ℝ) * pairCoefficient Y
  change |bandSum N ^ 2 - bandDiagonal N - loss| ≤ bandSum N ^ 2 + ↑N + |loss|
  have first := abs_add_le (bandSum N ^ 2 - bandDiagonal N) (-loss)
  have second : |bandSum N ^ 2 - bandDiagonal N| ≤ bandSum N ^ 2 + bandDiagonal N := by
    calc
      |bandSum N ^ 2 - bandDiagonal N| ≤ |bandSum N ^ 2| + |-bandDiagonal N| :=
        abs_add_le _ _
      _ = bandSum N ^ 2 + bandDiagonal N := by
        rw [abs_of_nonneg (sq_nonneg (bandSum N)), abs_neg, abs_of_nonneg d.1]
  rw [← sub_eq_add_neg, abs_neg] at first
  linarith

/-- Specialization using the pinned squarefree counting error at cube-root height. -/
theorem cube_root_balance_bound {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N →
      let Y := Nat.nthRoot 3 N
      |(∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y| ≤
        bandSum N ^ 2 + N + A * (N : ℝ) ^ (1 + e) := by
  obtain ⟨A,hA,err⟩ := actual_cube_root_error he
  refine ⟨A,hA,fun N hN => (balance_bound_from_band_square N _).trans ?_⟩
  apply add_le_add_right
  exact err N hN

/-- Apply an independently supplied square-root band bound at exponent loss e/2. -/
theorem cube_root_balance_of_band {e K : ℝ} (he : 0 < e)
    (hband : ∀ N : ℕ, 2 ≤ N → |bandSum N| ≤ K * (N : ℝ) ^ (1/2 + e/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let Y := Nat.nthRoot 3 N
      |(∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y| ≤
        C * (N : ℝ) ^ (1 + e) := by
  obtain ⟨A,hA,err⟩ := cube_root_balance_bound he
  refine ⟨K^2+1+A, by positivity, ?_⟩
  intro N hN
  have npos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have n1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have sq := pow_le_pow_left₀ (abs_nonneg _) (hband N hN) 2
  have hpow : ((N : ℝ) ^ (1/2+e/2)) ^ (2:ℕ) = (N : ℝ) ^ (1+e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul npos.le,
      show (1 / 2 + e / 2) * (↑(2 : ℕ) : ℝ) = 1 + e by push_cast; ring]
  rw [sq_abs, mul_pow, hpow] at sq
  have linear : (N : ℝ) ≤ (N : ℝ) ^ (1 + e) := by
    simpa using Real.rpow_le_rpow_of_exponent_le n1 (show (1 : ℝ) ≤ 1 + e by linarith)
  apply (err N hN).trans
  linarith

end

end AtlasPairs
