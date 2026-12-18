import SquarefreeBandClip
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Sqrt

/-! Exact arithmetic on full and clipped Möbius cofactor faces. -/

namespace FVLT.WalshFaceTransfer

open Finset
open scoped ArithmeticFunction.Moebius

def wheelBand (X B : ℕ) : Finset ℕ :=
  (SquarefreeBandClip.band X).filter fun q => q.Coprime B

def wheelSum (X B : ℕ) : ℤ :=
  ∑ q ∈ wheelBand X B, μ q

theorem mem_wheelBand {X B q : ℕ} :
    q ∈ wheelBand X B ↔ X < 2 * q ∧ q ≤ X ∧ q.Coprime (6 * B) := by
  simp only [wheelBand, mem_filter, SquarefreeBandClip.mem_band, Nat.coprime_mul_iff_right]
  tauto

private theorem scale_window (X m r : ℕ) (hr : 0 < r) :
    (X < 2 * (m * r) ∧ m * r ≤ X) ↔ (X / r < 2 * m ∧ m ≤ X / r) := by
  rw [Nat.div_lt_iff_lt_mul hr, Nat.le_div_iff_mul_le hr, Nat.mul_assoc]

/-- Contract all coordinates of `R` while retaining the coprimality condition from `C`. -/
theorem wheelSum_split (X R C : ℕ) (hB : Squarefree (R * C)) (hR6 : R.Coprime 6) :
    wheelSum X C = ∑ r ∈ R.divisors, μ r * wheelSum (X / r) (R * C) := by
  classical
  have hR : Squarefree R := (Nat.squarefree_mul_iff.mp hB).2.1
  have hRC : R.Coprime C := (Nat.squarefree_mul_iff.mp hB).1
  let source := (wheelBand X C).filter Squarefree
  let cofactors := fun r => (wheelBand (X / r) (R * C)).filter Squarefree
  let target := R.divisors.sigma cofactors
  have hsource : (∑ q ∈ source, μ q) = wheelSum X C :=
    sum_filter_of_ne fun q _ hq => by
      by_contra hn
      exact hq (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn)
  have bij :
      (∑ q ∈ source, μ q) = ∑ z ∈ target, μ z.1 * μ z.2 := by
    refine sum_bij' (fun q _ => ⟨q.gcd R, q / q.gcd R⟩)
      (fun z _ => z.2 * z.1) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq, hsq⟩ := mem_filter.mp hq
      obtain ⟨hlow, hhigh, hcop⟩ := mem_wheelBand.mp hq
      let r := q.gcd R
      let m := q / r
      have hqr : r ∣ q := Nat.gcd_dvd_left q R
      have hrR : r ∣ R := Nat.gcd_dvd_right q R
      have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
      have hmr : m * r = q := Nat.div_mul_cancel hqr
      have hmsq := Nat.squarefree_mul_iff.mp
        (by simpa only [hmr] using hsq : Squarefree (m * r))
      have hmR : m.Coprime R := by
        have h : m.Coprime (R / r) := Nat.coprime_div_gcd_div_gcd hr
        rw [← Nat.div_mul_cancel hrR]
        exact h.mul_right hmsq.1
      have hm6C : m.Coprime (6 * C) :=
        (Nat.coprime_mul_iff_left.mp (by simpa only [hmr] using hcop :
          (m * r).Coprime (6 * C))).1
      have hm6 := (Nat.coprime_mul_iff_right.mp hm6C).1
      have hmC := (Nat.coprime_mul_iff_right.mp hm6C).2
      have hw := (scale_window X m r hr).mp (by simpa only [hmr] using ⟨hlow, hhigh⟩ :
        X < 2 * (m * r) ∧ m * r ≤ X)
      exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hrR, hR.ne_zero⟩,
        mem_filter.mpr ⟨mem_wheelBand.mpr ⟨hw.1, hw.2, hm6.mul_right (hmR.mul_right hmC)⟩,
          hmsq.2.1⟩⟩
    · intro z hz
      obtain ⟨hr, hm⟩ := mem_sigma.mp hz
      obtain ⟨hm, hmsq⟩ := mem_filter.mp hm
      obtain ⟨hrR, _⟩ := Nat.mem_divisors.mp hr
      have hrpos := Nat.pos_of_mem_divisors hr
      obtain ⟨hlow, hhigh, hcop⟩ := mem_wheelBand.mp hm
      have hr6 := Nat.Coprime.coprime_dvd_left hrR hR6
      have hrsq := hR.squarefree_of_dvd hrR
      have hmR := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hcop).2).1
      have hm6C : z.2.Coprime (6 * C) := by
        obtain ⟨hm6, hmRC⟩ := Nat.coprime_mul_iff_right.mp hcop
        exact hm6.mul_right (Nat.coprime_mul_iff_right.mp hmRC).2
      have hr6C : z.1.Coprime (6 * C) :=
        hr6.mul_right (Nat.Coprime.coprime_dvd_left hrR hRC)
      have hw := (scale_window X z.2 z.1 hrpos).mpr ⟨hlow, hhigh⟩
      exact mem_filter.mpr ⟨mem_wheelBand.mpr ⟨hw.1, hw.2,
        Nat.coprime_mul_iff_left.mpr ⟨hm6C, hr6C⟩⟩,
          Nat.squarefree_mul_iff.mpr ⟨Nat.Coprime.coprime_dvd_right hrR hmR, hmsq, hrsq⟩⟩
    · intro q _
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left q R)
    · intro z hz
      obtain ⟨hr, hm⟩ := mem_sigma.mp hz
      obtain ⟨hrR, _⟩ := Nat.mem_divisors.mp hr
      have hrpos := Nat.pos_of_mem_divisors hr
      have hmR := (Nat.coprime_mul_iff_right.mp
        (Nat.coprime_mul_iff_right.mp (mem_wheelBand.mp (mem_filter.mp hm).1).2.2).2).1
      have hg : (z.2 * z.1).gcd R = z.1 := by
        calc
          (z.2 * z.1).gcd R = (z.2 * z.1).gcd (R / z.1 * z.1) := by rw [Nat.div_mul_cancel hrR]
          _ = z.2.gcd (R / z.1) * z.1 := Nat.gcd_mul_right _ _ _
          _ = z.1 := by rw [(Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hrR) hmR).gcd_eq_one, one_mul]
      change (⟨(z.2 * z.1).gcd R, (z.2 * z.1) / (z.2 * z.1).gcd R⟩ :
        Sigma (fun _ : ℕ => ℕ)) = z
      rw [hg, mul_comm z.2 z.1, Nat.mul_div_cancel_left _ hrpos]
    · intro q hq
      have hsq := (mem_filter.mp hq).2
      have hfactor : q / q.gcd R * q.gcd R = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q R)
      have hc := (Nat.squarefree_mul_iff.mp (by simpa only [hfactor] using hsq :
        Squarefree (q / q.gcd R * q.gcd R))).1
      change μ q = μ (q.gcd R) * μ (q / q.gcd R)
      rw [mul_comm, ← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, hfactor]
  rw [← hsource, bij]
  calc
    (∑ z ∈ target, μ z.1 * μ z.2) =
        ∑ r ∈ R.divisors, ∑ m ∈ cofactors r, μ r * μ m :=
      (Finset.sum_sigma' R.divisors cofactors (fun r m => μ r * μ m)).symm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [← Finset.mul_sum]
      congr 1
      exact sum_filter_of_ne fun m _ hm => by
        by_contra hn
        exact hm (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn)

def clippedTerm (X B d : ℕ) : ℤ :=
  if 4 * d ^ 2 ≤ X then wheelSum (X / d) B else 0

def fullFace (X R C e : ℕ) : ℤ :=
  ∑ r ∈ R.divisors, μ r * wheelSum (X / (e * r)) (R * C)

def clippedFace (X R C e : ℕ) : ℤ :=
  ∑ r ∈ R.divisors, μ r * clippedTerm X (R * C) (e * r)

theorem fullFace_eq_wheelSum (X R C e : ℕ)
    (hB : Squarefree (R * C)) (hR6 : R.Coprime 6) :
    fullFace X R C e = wheelSum (X / e) C := by
  rw [wheelSum_split (X / e) R C hB hR6]
  simp only [fullFace, Nat.div_div_eq_div_mul]

private theorem abs_wheelSum_le (X B : ℕ) : |wheelSum X B| ≤ (X : ℤ) + 1 := by
  unfold wheelSum
  calc
    |∑ q ∈ wheelBand X B, μ q| ≤ ∑ q ∈ wheelBand X B, |μ q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ wheelBand X B, (1 : ℤ) := by
      exact Finset.sum_le_sum fun q _ =>
        (ArithmeticFunction.abs_moebius_le_one : |μ q| ≤ 1)
    _ ≤ (X : ℤ) + 1 := by
      have hc : (wheelBand X B).card ≤ X + 1 := by
        simpa using card_le_card (show wheelBand X B ⊆ range (X + 1) from
          fun q hq => mem_range.mpr (Nat.lt_succ_of_le (mem_wheelBand.mp hq).2.1))
      simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] using
        (show ((wheelBand X B).card : ℤ) ≤ ((X + 1 : ℕ) : ℤ) by exact_mod_cast hc)

private theorem discarded_quotient (X d : ℕ) (hd : 0 < d) (hcut : X < 4 * d ^ 2) :
    X / d < 2 * (X.sqrt + 1) := by
  have hlow := Nat.sqrt_le X
  have hhigh := Nat.lt_succ_sqrt X
  have hs : X.sqrt < 2 * d := by
    by_contra! hn
    have hmul := Nat.mul_le_mul hn hn
    nlinarith
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  have hmul := Nat.mul_le_mul_right (X.sqrt + 1) (show X.sqrt + 1 ≤ 2 * d by omega)
  nlinarith

theorem abs_clipTerm_error_le (X B d : ℕ) (hd : 0 < d) :
    |wheelSum (X / d) B - clippedTerm X B d| ≤ (2 * (X.sqrt + 1) : ℤ) := by
  by_cases h : 4 * d ^ 2 ≤ X
  · simpa [clippedTerm, h] using (show (0 : ℤ) ≤ (X.sqrt : ℤ) + 1 by positivity)
  · simp only [clippedTerm, h, ite_false, sub_zero]
    apply (abs_wheelSum_le _ _).trans
    have hq := discarded_quotient X d hd (Nat.lt_of_not_ge h)
    exact_mod_cast (show X / d + 1 ≤ 2 * (X.sqrt + 1) by omega)

def clippingBound (X n : ℕ) : ℤ := 2 * (X.sqrt + 1) * n.divisors.card

theorem abs_fullFace_sub_clippedFace (X R C e : ℕ) (he : 0 < e) :
    |fullFace X R C e - clippedFace X R C e| ≤ clippingBound X R := by
  rw [fullFace, clippedFace, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    (∑ r ∈ R.divisors, |μ r * wheelSum (X / (e * r)) (R * C) -
        μ r * clippedTerm X (R * C) (e * r)|) ≤
        ∑ _r ∈ R.divisors, (2 * (X.sqrt + 1) : ℤ) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [← mul_sub, abs_mul]
      have h := abs_clipTerm_error_le X (R * C) (e * r)
        (Nat.mul_pos he (Nat.pos_of_mem_divisors hr))
      exact (mul_le_mul_of_nonneg_right
        (ArithmeticFunction.abs_moebius_le_one : |μ r| ≤ 1) (abs_nonneg _)).trans
        (by simpa only [one_mul] using h)
    _ = _ := by simp [clippingBound, mul_comm]

def fullBudget (X R C : ℕ) : ℤ := ∑ e ∈ C.divisors, |fullFace X R C e|

def clippedBudget (X R C : ℕ) : ℤ := ∑ e ∈ C.divisors, |clippedFace X R C e|

theorem abs_fullBudget_sub_clippedBudget (X R C : ℕ) :
    |fullBudget X R C - clippedBudget X R C| ≤ clippingBound X R * C.divisors.card := by
  rw [fullBudget, clippedBudget, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    (∑ e ∈ C.divisors, |(|fullFace X R C e| - |clippedFace X R C e|)|) ≤
        ∑ _e ∈ C.divisors, clippingBound X R := by
      apply Finset.sum_le_sum
      intro e he
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans
        (abs_fullFace_sub_clippedFace X R C e (Nat.pos_of_mem_divisors he))
    _ = _ := by simp [mul_comm]

theorem signed_band_clipping_error (X B : ℕ) (hB : Squarefree B) (hB6 : B.Coprime 6) :
    |wheelSum X 1 - clippedFace X B 1 1| ≤ clippingBound X B := by
  have h := fullFace_eq_wheelSum X B 1 1 (by simpa using hB) hB6
  rw [Nat.div_one] at h
  rw [← h]
  exact abs_fullFace_sub_clippedFace X B 1 1 (by decide)

theorem signed_band_of_clipped_bound (X B : ℕ) (hB : Squarefree B) (hB6 : B.Coprime 6)
    (A : ℤ) (hA : |clippedFace X B 1 1| ≤ A) :
    |wheelSum X 1| ≤ A + clippingBound X B := by
  calc
    |wheelSum X 1| ≤ |clippedFace X B 1 1| + |wheelSum X 1 - clippedFace X B 1 1| := by
      have h := abs_add_le (clippedFace X B 1 1) (wheelSum X 1 - clippedFace X B 1 1)
      rwa [show clippedFace X B 1 1 + (wheelSum X 1 - clippedFace X B 1 1) = wheelSum X 1 by ring] at h
    _ ≤ _ := add_le_add hA (signed_band_clipping_error X B hB hB6)

theorem signed_band_eq_fullFace_sum (X R C : ℕ) (hB : Squarefree (R * C))
    (hB6 : (R * C).Coprime 6) :
    wheelSum X 1 = ∑ e ∈ C.divisors, μ e * fullFace X R C e := by
  obtain ⟨hR6, hC6⟩ := Nat.coprime_mul_iff_left.mp hB6
  have hC := (Nat.squarefree_mul_iff.mp hB).2.2
  calc
    wheelSum X 1 = ∑ e ∈ C.divisors, μ e * wheelSum (X / e) C := by
      simpa only [mul_one] using wheelSum_split X C 1 (by simpa using hC) hC6
    _ = _ := Finset.sum_congr rfl fun e _ => by rw [fullFace_eq_wheelSum X R C e hB hR6]

theorem abs_signed_band_le_fullBudget (X R C : ℕ) (hB : Squarefree (R * C))
    (hB6 : (R * C).Coprime 6) : |wheelSum X 1| ≤ fullBudget X R C := by
  rw [signed_band_eq_fullFace_sum X R C hB hB6, fullBudget]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e _
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (ArithmeticFunction.abs_moebius_le_one : |μ e| ≤ 1) (abs_nonneg (fullFace X R C e))

/-- Transfer any bound on the clipped budget at this cutoff to the signed band.
The additive cost is measured by the divisor count of the original wheel. -/
theorem signed_band_le_clippedBudget_add_error (X R C : ℕ) (hB : Squarefree (R * C))
    (hB6 : (R * C).Coprime 6) :
    |wheelSum X 1| ≤ clippedBudget X R C + clippingBound X (R * C) := by
  have hcard := Nat.Coprime.card_divisors_mul (Nat.squarefree_mul_iff.mp hB).1
  have hbound : clippingBound X R * C.divisors.card = clippingBound X (R * C) := by
    simp only [clippingBound, hcard, Nat.cast_mul, mul_assoc]
  apply (abs_signed_band_le_fullBudget X R C hB hB6).trans
  have hdiff := (le_abs_self _).trans (abs_fullBudget_sub_clippedBudget X R C)
  rw [hbound] at hdiff
  omega

#print axioms fullFace_eq_wheelSum
#print axioms abs_fullBudget_sub_clippedBudget
#print axioms signed_band_clipping_error
#print axioms signed_band_of_clipped_bound
#print axioms signed_band_eq_fullFace_sum
#print axioms abs_signed_band_le_fullBudget
#print axioms signed_band_le_clippedBudget_add_error

end FVLT.WalshFaceTransfer
