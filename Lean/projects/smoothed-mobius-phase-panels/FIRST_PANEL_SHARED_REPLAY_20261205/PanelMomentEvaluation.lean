import PanelMomentReferenceTable
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! Exact Gaussian-integer evaluation of both 46-moment polynomials at every anchor. -/

open scoped BigOperators Real

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.PanelBatch

open Complex
local notation "ℤ[i]" => GaussianInt

def phaseCenter (reflected : Bool) : ℂ :=
  if reflected then (starRingEnd ℂ) (1 - center) else center

def phaseAnchor (reflected : Bool) (j : Fin 36) : ℂ :=
  if reflected then reflectedAnchor j else anchor j

def momentOffset (reflected : Bool) (j : Fin 36) : ℂ :=
  (phaseCenter reflected - phaseAnchor reflected j) / (7/25 : ℂ)

def expectedSumCenter (reflected : Bool) (j : Fin 36) : ℂ :=
  if reflected then reflectedSumCenter j else directSumCenter j

def momentModel (reflected : Bool) (j : Fin 36) : ℂ :=
  ∑ k : Fin 46, momentCenter reflected k * momentOffset reflected j ^ k.val

theorem phase_center_re (reflected : Bool) : 0 ≤ (phaseCenter reflected).re := by
  cases reflected <;> norm_num [phaseCenter, center, Complex.sub_re]

theorem phase_anchor_radius (reflected : Bool) (j : Fin 36) :
    ‖phaseAnchor reflected j - phaseCenter reflected‖ ≤ (7/25 : ℝ) := by
  cases reflected
  · exact anchor_radius j
  · simp only [phaseAnchor, phaseCenter, ↓reduceIte, reflectedAnchor]
    rw [← map_sub, show (1-(anchor j))-(1-center) = center-anchor j by ring]
    change ‖star (center - anchor j)‖ ≤ _
    rw [norm_star, norm_sub_rev]
    exact anchor_radius j

theorem moment_offset_norm (reflected : Bool) (j : Fin 36) : ‖momentOffset reflected j‖ ≤ 1 := by
  rw [momentOffset, norm_div, norm_sub_rev, show ‖(7/25 : ℂ)‖ = (7/25 : ℝ) by norm_num [norm_div]]
  exact (div_le_one (by norm_num)).2 (phase_anchor_radius reflected j)

private def offsetDen : ℕ := 7 * denominator
private def modelDen : ℕ := momentScale * offsetDen^45

private def centerRealNum : ℤ := 95 * 10^46
private def centerImagNum : ℤ := 12000701331193 * (10^48 / 4)

private def offsetNum (reflected : Bool) (j : Fin 36) : ℤ[i] :=
  ⟨(if reflected then -25 else 25) * (centerRealNum - reNum j),
    25 * (centerImagNum - imNum j)⟩

private def momentNum (reflected : Bool) (k : Fin 46) : ℤ[i] :=
  ⟨(momentNumerators reflected k).1, (momentNumerators reflected k).2⟩

private def modelNum (reflected : Bool) (j : Fin 36) : ℤ[i] :=
  ∑ k : Fin 46, momentNum reflected k * offsetNum reflected j ^ k.val *
    ((offsetDen ^ (45 - k.val) : ℕ) : ℤ[i])

private theorem center_of_gaussian (D : ℕ) (z : ℤ[i]) :
    rationalCenter D (z.re, z.im) = (z : ℂ) / D := by
  rw [GaussianInt.toComplex_def₂]
  apply Complex.ext <;> simp [rationalCenter]

private theorem offset_as_gaussian (r : Bool) (j : Fin 36) :
    momentOffset r j = (offsetNum r j : ℂ) / offsetDen := by
  rw [GaussianInt.toComplex_def₂]
  cases r <;> apply Complex.ext <;>
    norm_num [offsetNum, offsetDen, centerRealNum, centerImagNum, denominator, momentOffset,
      phaseCenter, phaseAnchor, reflectedAnchor, center, height, anchor, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] <;> ring

private theorem model_as_gaussian (r : Bool) (j : Fin 36) :
    momentModel r j = (modelNum r j : ℂ) / modelDen := by
  unfold momentModel modelNum
  simp only [map_sum, map_mul, map_pow, map_natCast]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [momentCenter, show rationalCenter momentScale (momentNumerators r k) =
      (momentNum r k : ℂ)/momentScale by exact center_of_gaussian _ (momentNum r k), offset_as_gaussian]
  have hk' : k.val ≤ 45 := by omega
  have hD : (offsetDen : ℂ) ≠ 0 := by norm_num [offsetDen, denominator]
  have hM : (momentScale : ℂ) ≠ 0 := by norm_num [momentScale]
  have hpow : (offsetDen : ℂ)^45 = (offsetDen : ℂ)^(45-k.val) * (offsetDen : ℂ)^k.val := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [div_pow, modelDen]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [hpow]
  field_simp

private def expectedNum (r : Bool) (j : Fin 36) : ℤ × ℤ :=
  (if r then reflectedSumNumerators else directSumNumerators)[j.val]!

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem integer_comparisons : ∀ (r : Bool) (j : Fin 36),
    |(modelNum r j).re*10^21 - (expectedNum r j).1*modelDen| * 10^13 ≤ (modelDen : ℤ)*10^21 ∧
    |(modelNum r j).im*10^21 - (expectedNum r j).2*modelDen| * 10^13 ≤ (modelDen : ℤ)*10^21 := by
  decide

private theorem component_bound {a b : ℤ}
    (h : |a*10^21 - b*modelDen| * 10^13 ≤ (modelDen : ℤ)*10^21) :
    |(a : ℝ)/modelDen - (b : ℝ)/10^21| ≤ (1/10^13 : ℝ) := by
  have hd : (0 : ℝ) < modelDen := by norm_num [modelDen, momentScale, offsetDen, denominator]
  have hc : |(a : ℝ)*10^21 - (b : ℝ)*modelDen| * 10^13 ≤ (modelDen : ℝ)*10^21 := by
    exact_mod_cast h
  rw [show (a : ℝ)/modelDen - (b : ℝ)/10^21 =
      ((a : ℝ)*10^21 - (b : ℝ)*modelDen)/((modelDen : ℝ)*10^21) by field_simp,
    abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (modelDen : ℝ)*10^21), div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((modelDen : ℝ)*10^21) / 10^13 := (le_div_iff₀ (by norm_num)).2 hc
    _ = _ := by ring

/-- The exact rational moment model is within the assigned disk at every anchor. -/
theorem moment_model_disk (r : Bool) (j : Fin 36) :
    ‖momentModel r j - expectedSumCenter r j‖ ≤ (2/10^13 : ℝ) := by
  rw [model_as_gaussian, ← center_of_gaussian]
  have hh : expectedSumCenter r j = rationalCenter (10^21) (expectedNum r j) := by cases r <;> rfl
  rw [hh]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  dsimp only [rationalCenter]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (1/10^13 : ℝ) + 1/10^13 :=
      add_le_add (component_bound (integer_comparisons r j).1)
        (component_bound (integer_comparisons r j).2)
    _ = _ := by ring

#print axioms moment_model_disk

end FVLT.PhaseAwarePanels.FirstPanel.PanelBatch
