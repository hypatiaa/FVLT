import VirasoroVacuumBridge
import PolynomialModes

/-! Vacuum coefficients for different mode indices. All coordinates here are
those of the ambient oscillator polynomial and the vacuum is the constant 1. -/

noncomputable section

open Finset MvPolynomial
namespace FVLT.VacuumOperators

theorem negativeMode_constantCoeff (cutoff m : ℕ) (v : Fock) :
    constantCoeff (negativeMode cutoff m (fun _ => True) v) = 0 := by
  simp [negativeMode, pairCreation, LinearMap.sum_apply, LinearMap.comp_apply,
    create_apply, MvPolynomial.smul_eq_C_mul]

theorem pairRemoval_creation_of_ne {m n : ℕ} (hne : m ≠ n) :
    pairRemoval m (fun _ => True) (pairCreation n (fun _ => True) vacuum) = 0 := by
  simp only [pairRemoval, pairCreation, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, map_smul, map_sum, create_apply, vacuum, mul_one]
  apply smul_eq_zero_of_right
  apply sum_eq_zero
  intro i hi
  apply smul_eq_zero_of_right
  apply sum_eq_zero
  intro j hj
  have hi' := (mem_Ioo.mp (mem_filter.mp hi).1).2
  have hj' := (mem_Ioo.mp (mem_filter.mp hj).1).2
  rw [double_annihilation]
  split_ifs <;> first | omega | simp_all

/-- Evaluating an ordered product with a positive outer and negative inner
mode selects exactly the opposite-index contraction. The cutoffs may differ. -/
theorem finite_mixed_vacuum (c d m n : ℕ) :
    constantCoeff (positiveMode c m (fun _ => True)
      (negativeMode d n (fun _ => True) vacuum)) =
      if m = n then ((m : ℚ) ^ 3 - m) / 12 else 0 := by
  by_cases h : m = n
  · subst n
    rw [ite_eq_left rfl, negativeMode_vacuum]
    simpa only [FVLT.VirasoroReadout.vacuumCommutatorReadout, positiveMode_vacuum,
      map_zero, sub_zero, negativeMode_vacuum] using
      FVLT.VirasoroReadout.ambient_vacuum_commutator c m
  · rw [ite_eq_right h, negativeMode_vacuum, positiveMode_readout,
         pairRemoval_creation_of_ne h, map_zero]

private theorem mode_vacuum_nonneg {m : ℤ} (hm : 0 ≤ m) :
    mode m vacuum = 0 := by
  rw [mode_eq_truncMode m vacuum (c := vacuum.vars.sup id + 1) (by omega)]
  simp [truncMode, Int.not_lt.mpr hm, positiveMode_vacuum]

private theorem mode_negative_readout {m : ℤ} (hm : m < 0) (v : Fock) :
    constantCoeff (mode m v) = 0 := by
  rw [mode_eq_truncMode m v (c := v.vars.sup id + 1) (by omega)]
  simp [truncMode, hm, negativeMode_constantCoeff]

theorem mode_vacuum_constantCoeff (m : ℤ) : constantCoeff (mode m vacuum) = 0 := by
  by_cases hm : m < 0
  · exact mode_negative_readout hm vacuum
  · rw [mode_vacuum_nonneg (le_of_not_gt hm), map_zero]

private theorem mode_positive_negative_coeff {m n : ℤ} (hm : 0 ≤ m) (hn : n < 0) :
    constantCoeff (mode m (mode n vacuum)) =
      if m + n = 0 then ((m : ℚ)^3 - m)/12 else 0 := by
  rw [mode_eq_truncMode m (mode n vacuum)
    (c := (mode n vacuum).vars.sup id + 1) (by omega)]
  rw [mode_eq_truncMode n vacuum (c := vacuum.vars.sup id + 1) (by omega)]
  simp only [truncMode, hn, Int.not_lt.mpr hm, ite_true, ite_false, finite_mixed_vacuum]
  have hm' : (m.natAbs : ℤ) = m := (Int.eq_natAbs_of_nonneg hm).symm
  have hn' : (n.natAbs : ℤ) = -n := by omega
  have heq : m.natAbs = n.natAbs ↔ m+n = 0 := by omega
  have hq : (m.natAbs : ℚ) = (m : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℚ)) hm'
  simp only [heq, hq]

/-- The central coefficient is supported exactly on the opposite-index
diagonal, with the sign determined by the outer mode. -/
theorem mode_vacuum_bracket (m n : ℤ) :
    constantCoeff (mode m (mode n vacuum) - mode n (mode m vacuum)) =
      if m + n = 0 then ((m : ℚ)^3 - m)/12 else 0 := by
  rw [map_sub]
  rcases lt_or_ge m 0 with hm | hm <;> rcases lt_or_ge n 0 with hn | hn
  · rw [mode_negative_readout hm, mode_negative_readout hn, sub_zero, ite_eq_right (by omega)]
  · rw [mode_negative_readout hm, mode_positive_negative_coeff hn hm]
    by_cases hmn : m+n = 0
    · rw [ite_eq_left hmn, ite_eq_left (by omega)]
      have h : n = -m := by omega
      rw [h, Int.cast_neg]
      ring
    · rw [ite_eq_right hmn, ite_eq_right (by omega), sub_zero]
  · rw [mode_negative_readout hn, sub_zero, mode_positive_negative_coeff hm hn]
  · simp only [mode_vacuum_nonneg hn, mode_vacuum_nonneg hm, map_zero, sub_zero]
    split_ifs with h
    · have hz : m = 0 := by omega
      simp [hz]
    · rfl

end FVLT.VacuumOperators
