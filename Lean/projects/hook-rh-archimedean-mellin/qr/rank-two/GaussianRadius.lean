import ScalarGaussianQR
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The pushforward of the actual scalar complex Gaussian by the squared norm. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RelativeFock

def squaredRadius (z : ℂ) : ℝ := ‖z‖ ^ 2

theorem squaredRadius_measurable : Measurable squaredRadius := by
  unfold squaredRadius
  fun_prop

private theorem sqImage_Ioi :
    (fun r : ℝ ↦ r ^ 2) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact sq_pos_of_pos (mem_Ioi.mp hr)
  · intro ht
    exact ⟨Real.sqrt t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩

private theorem sqJacobian (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ), g t) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * g (r ^ 2) := by
  conv_lhs => rw [← sqImage_Ioi]
  refine (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f := fun r : ℝ ↦ r ^ 2) (f' := fun r ↦ 2 * r) ?_ ?_ g).trans ?_
  · intro r _
    simpa using ((hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi 0))
  · intro r hr s hs hrs
    have hr' : 0 < r := hr
    have hs' : 0 < s := hs
    nlinarith
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [abs_of_pos (mul_pos two_pos (mem_Ioi.mp hr))]

/-- Test function form of the scalar squared-radius law, in which the angular
interval and the change of variables are both explicit. -/
theorem complexGaussian_radial_lintegral (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (squaredRadius z) ∂complexGaussian) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * F t := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-t)) * F t
  let ang : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * Real.pi))
  have hd : Measurable (fun z ↦ ENNReal.ofReal (complexGaussianDensity z)) := by
    unfold complexGaussianDensity
    fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hcomp : Measurable (fun z ↦ F (squaredRadius z)) := hF.comp squaredRadius_measurable
  unfold complexGaussian
  rw [lintegral_withDensity_eq_lintegral_mul volume hd hcomp,
    ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * (ENNReal.ofReal (complexGaussianDensity (Complex.polarCoord.symm p)) *
        F (squaredRadius (Complex.polarCoord.symm p)))) = ∫⁻ t in Ioi (0 : ℝ), g t
  have hprod : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * (ENNReal.ofReal (complexGaussianDensity (Complex.polarCoord.symm p)) *
        F (squaredRadius (Complex.polarCoord.symm p)))) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (ENNReal.ofReal (2 * p.1) * g (p.1 ^ 2)) * ang := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    simp only [complexGaussianDensity, squaredRadius, Complex.norm_polarCoord_symm,
      abs_of_pos hr, g, ang]
    let e := Real.exp (-p.1 ^ 2)
    have hc : ENNReal.ofReal p.1 * ENNReal.ofReal (Real.pi⁻¹ * e) =
        (ENNReal.ofReal (2 * p.1) * ENNReal.ofReal e) *
          ENNReal.ofReal (1 / (2 * Real.pi)) := by
      rw [← ENNReal.ofReal_mul hr.le,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * p.1),
        ← ENNReal.ofReal_mul (by dsimp [e]; positivity)]
      congr 1
      field_simp [Real.pi_ne_zero]
    calc
      _ = (ENNReal.ofReal p.1 * ENNReal.ofReal (Real.pi⁻¹ * e)) * F (p.1 ^ 2) := by
        rw [mul_assoc]
      _ = _ := by rw [hc]; dsimp [e]; ac_rfl
  rw [hprod, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod_mul (f := fun r : ℝ ↦ ENNReal.ofReal (2 * r) * g (r ^ 2))
    (g := fun _ : ℝ ↦ ang) (by fun_prop) (by fun_prop)]
  have hθ : (∫⁻ _ : ℝ in Ioo (-Real.pi) Real.pi, ang) = 1 := by
    simp only [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, ang]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.pi))]
    rw [one_div_mul_cancel (by positivity : 2 * Real.pi ≠ 0), ENNReal.ofReal_one]
  rw [hθ, mul_one, ← sqJacobian]

/-- The squared norm of a scalar standard complex Gaussian is a rate-one exponential. -/
theorem complexGaussian_squaredRadius_map :
    Measure.map squaredRadius complexGaussian = gammaMeasure 1 1 := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hg : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [lintegral_map hF squaredRadius_measurable, complexGaussian_radial_lintegral F hF,
    gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume hg hF]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hzero : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hzero] with t ht
  simp only [Pi.mul_apply]
  rcases lt_or_gt_of_ne ht with hn | hp
  · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt.mpr hn.le), gammaPDF_of_neg hn]
  · simp [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from hp),
      gammaPDF_of_nonneg hp.le, Real.Gamma_one]

/-- A scalar Gaussian has no atoms because its measure has a Lebesgue density. -/
theorem complexGaussian_no_atoms : NullSingletonClass complexGaussian := by
  constructor
  intro z
  exact (withDensity_absolutelyContinuous _ _) (measure_singleton z)

theorem complexGaussian_probability : IsProbabilityMeasure complexGaussian := by
  constructor
  have hp := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  simpa only [Measure.map_apply squaredRadius_measurable MeasurableSet.univ,
    preimage_univ] using
      (show Measure.map squaredRadius complexGaussian univ = 1 by
        rw [complexGaussian_squaredRadius_map]
        exact hp.measure_univ)

end RelativeFock

#print axioms RelativeFock.complexGaussian_squaredRadius_map
#print axioms RelativeFock.complexGaussian_no_atoms
#print axioms RelativeFock.complexGaussian_probability
