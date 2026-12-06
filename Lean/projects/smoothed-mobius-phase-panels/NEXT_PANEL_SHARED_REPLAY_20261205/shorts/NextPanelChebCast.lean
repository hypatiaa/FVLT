module

public import NextPanelChebApprox
public import PanelMomentPhase

/-! Interpret the checked Gaussian integer series and the new anchored offsets. -/

@[expose] public section

open scoped BigOperators Nat
open Complex
namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

open FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

noncomputable section

theorem next_gauss_natCast (n : ℕ) : ((n : GaussianInt) : ℂ) = (n : ℂ) :=
  map_natCast GaussianInt.toComplex n

theorem next_gauss_intCast (n : ℤ) : ((n : GaussianInt) : ℂ) = (n : ℂ) :=
  map_intCast GaussianInt.toComplex n

def phaseAnchor (r : Bool) (j : Fin 36) : ℂ := if r then reflectedAnchor j else anchor j

def expectedSumCenter (r : Bool) (j : Fin 36) : ℂ :=
  if r then reflectedSumCenter j else directSumCenter j

def nextChebZ (r : Bool) (j : Fin 36) : ℂ :=
  -(27/4 : ℂ) * (phaseAnchor r j - ordinate r)

private theorem ordinate_reflection : ordinate true = (starRingEnd ℂ) (1 - ordinate false) := by
  apply Complex.ext <;> norm_num [ordinate, Complex.sub_re, Complex.sub_im]

private theorem center_displacement : center - ordinate false = (1/2 : ℂ) * I := by
  apply Complex.ext <;> norm_num [center, NextPanel.height, ordinate,
    FVLT.PhaseAwarePanels.FirstPanel.SharedShorts.height, sigma,
    Enclosure.sfrac_false_div, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

theorem next_phase_offset_small (r : Bool) (j : Fin 36) :
    ‖phaseAnchor r j - ordinate r‖ ≤ (39/50 : ℝ) := by
  have h : ‖anchor j - ordinate false‖ ≤ (39/50 : ℝ) := by
    rw [show anchor j - ordinate false = (anchor j - center) + (center - ordinate false) by ring]
    have hc : ‖center - ordinate false‖ = (1/2 : ℝ) := by
      rw [center_displacement, norm_mul, Complex.norm_I]
      norm_num [norm_div]
    have ht := norm_add_le (anchor j-center) (center-ordinate false)
    linarith [anchor_radius j]
  cases r
  · exact h
  · simp only [phaseAnchor, ↓reduceIte, reflectedAnchor, ordinate_reflection]
    rw [← map_sub, show 1-anchor j-(1-ordinate false) = -(anchor j-ordinate false) by ring]
    change ‖star (-(anchor j-ordinate false))‖ ≤ _
    rw [norm_star, norm_neg]
    exact h

theorem next_cheb_z_small (r : Bool) (j : Fin 36) : ‖nextChebZ r j‖ ≤ (11/2 : ℝ) := by
  rw [nextChebZ, norm_mul, norm_neg]
  have hz : ‖(27/4 : ℂ)‖ = (27/4 : ℝ) := by norm_num [norm_div]
  rw [hz]
  exact (mul_le_mul_of_nonneg_left (next_phase_offset_small r j) (by norm_num)).trans (by norm_num)

theorem nextChebZ_cast (r : Bool) (j : Fin 36) :
    (chebZNum r j : ℂ) / chebArgDen = nextChebZ r j := by
  cases r <;> apply Complex.ext <;>
    norm_num [GaussianInt.toComplex_def₂, chebZNum, chebArgDen, denominator, nextChebZ,
      phaseAnchor, reflectedAnchor, anchor, ordinate, sigma,
      FVLT.PhaseAwarePanels.FirstPanel.SharedShorts.height, Enclosure.sfrac_false_div,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply] <;> ring

theorem seriesDen_pos : (0 : ℝ) < chebSeriesDen := by
  unfold chebSeriesDen chebArgDen denominator
  positivity

theorem weightDen_pos : (0 : ℝ) < chebWeightDen := by
  exact_mod_cast (show 0 < chebWeightDen by unfold chebWeightDen chebSeriesDen chebArgDen denominator; positivity)

private theorem chebTaylor_cast (r : Bool) (j : Fin 36) (n : Fin 46) :
    (chebTaylorNum r j n : ℂ) / chebSeriesDen =
      nextChebZ r j ^ n.val / ((n.val)! : ℂ) * (1/2 : ℂ)^n.val := by
  have hn : n.val ≤ 45 := by omega
  have hfact : (((45 : ℕ)! / (n.val)! : ℕ) : ℂ) * ((n.val)! : ℂ) = ((45 : ℕ)! : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hn)
  have hfactG : (((45 : ℕ)! / (n.val)! : ℕ) : GaussianInt) * ((n.val)! : GaussianInt) =
      ((45 : ℕ)! : GaussianInt) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hn)
  have hfG : ((n.val)! : GaussianInt) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n.val
  have hdivG : ((45 : ℕ)! : GaussianInt) / ((n.val)! : GaussianInt) =
      (((45 : ℕ)! / (n.val)! : ℕ) : GaussianInt) := by
    have hdiv : ((n.val)! : GaussianInt) ∣ ((45 : ℕ)! : GaussianInt) :=
      ⟨(((45 : ℕ)! / (n.val)! : ℕ) : GaussianInt), by
        rw [mul_comm]
        exact hfactG.symm⟩
    apply mul_left_cancel₀ hfG
    rw [EuclideanDomain.mul_div_cancel' hfG hdiv, mul_comm]
    exact hfactG.symm
  have hD : (chebArgDen : ℂ) ≠ 0 := by norm_num [chebArgDen,denominator]
  have hf : ((n.val)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n.val
  have h45 : ((45 : ℕ)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 45
  have hpow : (2*(chebArgDen : ℂ))^45 =
      (2*(chebArgDen : ℂ))^(45-n.val) * (2*(chebArgDen : ℂ))^n.val := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [← nextChebZ_cast, div_pow, div_pow, chebTaylorNum, hdivG, chebSeriesDen]
  simp only [map_mul, map_pow, next_gauss_natCast, map_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    one_pow]
  rw [hpow, mul_pow]
  field_simp
  linear_combination ((chebZNum r j : ℂ)^n.val * (chebArgDen : ℂ)^n.val * 2^n.val) * hfact

theorem chebPrefactor_cast (r : Bool) (j : Fin 36) :
    (chebPrefactorNum r j : ℂ) / chebSeriesDen = smallExpPoly (nextChebZ r j) := by
  rw [chebPrefactorNum, smallExpPoly, ← Fin.sum_univ_eq_sum_range]
  simp only [map_sum, map_mul, map_pow, map_ofNat, next_gauss_natCast,
    Nat.cast_pow, Nat.cast_ofNat, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  rw [show (chebTaylorNum r j n : ℂ)*2^n.val/chebSeriesDen =
      ((chebTaylorNum r j n : ℂ)/chebSeriesDen)*2^n.val by ring,
    chebTaylor_cast]
  rw [mul_assoc, ← mul_pow]
  norm_num

theorem chebCoeff_cast (r : Bool) (j : Fin 36) (k : ℕ) :
    (chebCoeffNum r j k : ℂ) / chebSeriesDen = nextChebCoeff (nextChebZ r j) k := by
  rw [chebCoeffNum, nextChebCoeff, ← Fin.sum_univ_eq_sum_range]
  simp only [map_sum, map_mul, map_natCast, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  rw [show (chebTaylorNum r j n : ℂ)*(chebLane n.val k : ℂ)/chebSeriesDen =
      ((chebTaylorNum r j n : ℂ)/chebSeriesDen)*(chebLane n.val k : ℂ) by ring,
    chebTaylor_cast]

end
end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
