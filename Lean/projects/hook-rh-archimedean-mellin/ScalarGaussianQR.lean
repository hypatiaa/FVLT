import ArchimedeanGammaMoments
import Mathlib.MeasureTheory.Integral.Gamma

/-! The actual scalar complex Gaussian and its squared QR radius. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace RelativeFock

def complexGaussianDensity (z : ℂ) : ℝ :=
  (Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2)

def complexGaussian : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (complexGaussianDensity z)

def scalarQRMoment (B : ℕ) (t : ℝ) (z : ℂ) : ℝ :=
  ‖z ^ B‖ ^ 2 * (‖z‖ ^ 2 : ℝ) ^ t

/-- The scalar weighted moment under the complex Gaussian with density
π⁻¹ exp(-‖z‖²). The squared diagonal of positive QR is ‖z‖². -/
theorem scalarGaussian_weighted_qr_moment (B : ℕ) (t : ℝ)
    (ht : 0 < (B : ℝ) + 1 + t) :
    Integrable (scalarQRMoment B t) complexGaussian ∧
      (∫ z, scalarQRMoment B t z ∂complexGaussian) = Real.Gamma ((B : ℝ) + 1 + t) := by
  have hd : Measurable (fun z ↦ ENNReal.ofReal (complexGaussianDensity z)) := by
    unfold complexGaussianDensity
    fun_prop
  have hf : ∀ᵐ z : ℂ ∂volume, ENNReal.ofReal (complexGaussianDensity z) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hn : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  have hkernel :
      (fun z : ℂ ↦ (ENNReal.ofReal (complexGaussianDensity z)).toReal • scalarQRMoment B t z)
        =ᵐ[volume] fun z ↦ (Real.pi)⁻¹ *
          (‖z‖ ^ (2 * ((B : ℝ) + t)) * Real.exp (-‖z‖ ^ (2 : ℝ))) := by
    filter_upwards [hn] with z hz
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [ENNReal.toReal_ofReal (by unfold complexGaussianDensity; positivity)]
    simp only [smul_eq_mul, complexGaussianDensity, scalarQRMoment, norm_pow]
    rw [← Real.rpow_two (‖z‖), ← Real.rpow_natCast (‖z‖) B,
      ← Real.rpow_two (‖z‖ ^ (B : ℝ)),
      ← Real.rpow_mul hz'.le, ← Real.rpow_mul hz'.le]
    rw [show (B : ℝ) * 2 = 2 * (B : ℝ) by ring, ← Real.rpow_add hz',
      ← mul_add]
    ring
  have hEuler := Complex.integral_rpow_mul_exp_neg_rpow (p := 2)
    (q := 2 * ((B : ℝ) + t)) (by norm_num) (by linarith)
  have hval : (∫ z : ℂ, ‖z‖ ^ (2 * ((B : ℝ) + t)) * Real.exp (-‖z‖ ^ (2 : ℝ))) =
      Real.pi * Real.Gamma ((B : ℝ) + 1 + t) := by
    rw [hEuler]
    rw [show (2 * ((B : ℝ) + t) + 2) / 2 = (B : ℝ) + 1 + t by ring]
    ring
  have hcalc : (∫ z : ℂ, (ENNReal.ofReal (complexGaussianDensity z)).toReal • scalarQRMoment B t z) =
      Real.Gamma ((B : ℝ) + 1 + t) := by
    rw [integral_congr_ae hkernel, integral_const_mul, hval]
    field_simp [Real.pi_ne_zero]
  constructor
  · rw [complexGaussian, integrable_withDensity_iff_integrable_smul' hd hf]
    by_contra h
    rw [integral_undef h] at hcalc
    exact (Real.Gamma_pos_of_pos ht).ne hcalc
  · rw [complexGaussian, integral_withDensity_eq_integral_toReal_smul hd hf]
    exact hcalc

/-- The actual scalar Gaussian Mellin ratio after normalization by the hook norm. -/
theorem scalarGaussian_normalized_qr_moment (B : ℕ) (t : ℝ)
    (ht : 0 < (B : ℝ) + 1 + t) :
    (∫ z, scalarQRMoment B t z ∂complexGaussian) /
      (∫ z, ‖z ^ B‖ ^ 2 ∂complexGaussian) =
      Real.Gamma ((B : ℝ) + 1 + t) / Real.Gamma ((B : ℝ) + 1) := by
  have h := (scalarGaussian_weighted_qr_moment B 0 (by positivity)).2
  simp only [scalarQRMoment, Real.rpow_zero, mul_one, add_zero] at h
  rw [(scalarGaussian_weighted_qr_moment B t ht).2, h]

end RelativeFock

#print axioms RelativeFock.scalarGaussian_weighted_qr_moment
#print axioms RelativeFock.scalarGaussian_normalized_qr_moment
