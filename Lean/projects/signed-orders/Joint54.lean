import Blocks54
import D54Sectors
open Finset ArithmeticFunction Fixed54 Blocks54 D54Sectors CommonFibre50
namespace Joint54
theorem same (k : ℕ) : slice k = (V k : ℚ) := by
  unfold slice V band
  rw [Int.cast_sum, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hs : Squarefree n
  · simp [mass,hs]
  · simp [mass,hs,moebius_eq_zero_of_not_squarefree hs]

theorem first_groups {K : ℕ} (hk : 0 < K) :
    (∑ k ∈ Icc 1 K, (V k : ℚ) * (1/(k:ℚ) - 1/((k:ℚ)+1))) ≠ 0 := by
  simp_rw [← same]
  change (∑ k ∈ grid K, slice k * delta k) ≠ 0
  by_cases h : 5 ≤ K
  · exact no_fixed_balance K h
  · have hu : K ≤ 4 := by omega
    interval_cases K <;> decide +kernel

theorem kernel_expansion (L t : ℝ) (hL : 0 < L) (ht : 2*t ≤ L) :
    1 / (L-t) = 1 / L + t / L^2 + t^2 / (L^2 * (L-t)) := by
  have hh : 0 < L-t := by linarith
  field_simp
  ring

theorem kernel_error (L t : ℝ) (hL : 0 < L) (ht : 2*t ≤ L) :
    |1 / (L-t) - (1/L + t/L^2)| ≤ 2*t^2/L^3 := by
  rw [kernel_expansion L t hL ht,add_sub_cancel_left]
  have hh : 0 < L-t := by linarith
  rw [abs_of_nonneg (by positivity)]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ L-2*t by linarith)]
#print axioms first_groups
#print axioms kernel_error
end Joint54
