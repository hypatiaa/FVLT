import Mathlib
namespace SignedCut
open Finset
variable {ι : Type} (s : Finset ι)
theorem localWeight (p : ℝ) (h : 0 < p) : 1/(p+1) - 1 = -(p/(p+1)) := by
  have : 0 < p+1 := by linarith
  field_simp
  ring

theorem localForbidden : (1:ℝ) - 1 = 0 := by norm_num

theorem dividesShift (r t q d : ℕ) (a : q ∣ r) (b : q ∣ d) (c : d ∣ r+t) :
    q ∣ t := (Nat.dvd_add_right a).mp (dvd_trans b c)

theorem blockCount (R d q T : ℝ) (a : 0 < d) (b : 0 < q) (c : d ≤ 3*R)
    (u : 0 ≤ T) : (T/q)*(R/d+1)*q ≤ 4*R*T/d := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right c u]

theorem beyond (d D a : ℝ) (u : 0 < D) (v : D ≤ d) (w : 0 ≤ a) :
    a / d ≤ (a / Real.sqrt d) / Real.sqrt D := by
  have : 0 < d := by linarith
  have g := Real.sqrt_le_sqrt v
  have h := Real.sq_sqrt this.le
  have i : 0 < Real.sqrt D := Real.sqrt_pos.mpr u
  have j : 0 < Real.sqrt d := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g j.le) w, congrArg (fun z => a*z) h]

theorem smooth (p : ℝ) (a : 2 ≤ p) :
    2 * p / (p-1) ≤ 4 := by
  rw [div_le_iff₀ (by linarith : 0 < p-1)]
  linarith

theorem tentBound (a b c e : ℝ) (p : 0 ≤ a) :
    max 0 (min a b - max 0 (c-e)) ≤ a := by grind

theorem variation (a b c d : ℝ) (p : a ≤ c) (q : b ≤ d) :
    |(c-d)-(a-b)| ≤ (c-a)+(d-b) := by grind

theorem holdBlock (z f : ι → ℝ) (c M : ℝ)
    (u : ∀ i ∈ s, |z i-c| ≤ M) (v : ∀ i ∈ s, |f i| ≤ 1) :
    |(∑ i ∈ s, z i*f i) - c*(∑ i ∈ s, f i)| ≤ s.card*M := by
  rw [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ s, M := by
      apply sum_le_sum
      intro i hi
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (v i hi)).trans (u i hi)
    _ = _ := by simp

theorem mean (f : ι → ℝ) :
    (∑ i ∈ s, |f i|)^2 ≤ s.card * ∑ i ∈ s, (f i)^2 := by
  simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |f i|)

theorem repeats (d R H E : ℝ) (a : 0 < d) :
    d * (R/d * (H/d) * E) = R*H*E/d := by field_simp

theorem exponents :
    (511:ℚ)/1000 + 2*(3/40) = 661/1000 ∧
    (489:ℚ)/1000 + 3/40 + 86/1000 + 5/1000 ≤ 661/1000 ∧
    (2:ℚ)/3 + 3/40 - 86/1000 < 661/1000 ∧
    (661:ℚ)/1000 < 665/1000 ∧
    (1:ℚ) + 2*(3/40) - 415/1000 < 665/1000 + 3/40 ∧
    (416:ℚ)/1000 * (1/6+1/300) < 74/1000 ∧ (74:ℚ)/1000 < 3/40 := by norm_num

theorem target (L T E : ℝ) (p : 0 < L) (q : 0 < E) :
    L*T/E ≤ L ↔ T ≤ E := by
  rw [div_le_iff₀ q, mul_le_mul_iff_right₀ p]
end SignedCut
#print axioms SignedCut.localWeight
#print axioms SignedCut.localForbidden
#print axioms SignedCut.dividesShift
#print axioms SignedCut.blockCount
#print axioms SignedCut.beyond
#print axioms SignedCut.smooth
#print axioms SignedCut.tentBound
#print axioms SignedCut.variation
#print axioms SignedCut.holdBlock
#print axioms SignedCut.mean
#print axioms SignedCut.repeats
#print axioms SignedCut.exponents
#print axioms SignedCut.target
