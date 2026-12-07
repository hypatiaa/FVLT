import ScalarGaussianQR
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Mixed monomial moments for the same Gaussian as the staircase QR bridge. -/

open MeasureTheory Complex
open scoped ENNReal ComplexConjugate

noncomputable section

namespace RelativeFock

private def unitRotation (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ ℂ u (by
    intro h
    simp [h] at hu)).restrictScalars ℝ
  norm_map' z := by
    change ‖u * z‖ = ‖z‖
    rw [norm_mul, hu, one_mul]

/-- Rotation invariance for the Gaussian density used in the QR and Mellin proofs. -/
theorem complexGaussian_rotation (u : ℂ) (hu : ‖u‖ = 1) :
    MeasurePreserving (unitRotation u hu) complexGaussian complexGaussian := by
  let e := unitRotation u hu
  let d : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (complexGaussianDensity z)
  have hd : Measurable d := by unfold d complexGaussianDensity; fun_prop
  have hinv (z : ℂ) : d (e z) = d z := by
    simp only [d, complexGaussianDensity, e.norm_map]
  refine ⟨e.continuous.measurable, ?_⟩
  change Measure.map e (volume.withDensity d) = volume.withDensity d
  apply Measure.ext_of_lintegral
  intro f hf
  have hcomp : Measurable (fun z ↦ f (e z)) := hf.comp e.continuous.measurable
  rw [lintegral_map hf e.continuous.measurable,
    lintegral_withDensity_eq_lintegral_mul volume hd hcomp,
    lintegral_withDensity_eq_lintegral_mul volume hd hf]
  have h := (lintegral_map (μ := volume) (hd.mul hf) e.continuous.measurable).symm
  rw [e.measurePreserving.map_eq] at h
  simpa only [Pi.mul_apply, hinv] using h

def mixed (a b : ℕ) (z : ℂ) : ℂ := (star z) ^ a * z ^ b

private theorem mixed_integrable (a b : ℕ) :
    Integrable (mixed a b) complexGaussian := by
  have hi (n : ℕ) : Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * n)) complexGaussian := by
    have h := (scalarGaussian_weighted_qr_moment n 0 (by positivity)).1
    change Integrable (fun z ↦ scalarQRMoment n 0 z) complexGaussian at h
    simpa [scalarQRMoment, norm_pow, ← pow_mul, Nat.mul_comm] using h
  apply ((hi 0).add (hi (a + b))).mono' (by unfold mixed; fun_prop)
  apply ae_of_all
  intro z
  simp only [Pi.add_apply, Nat.mul_zero, pow_zero, mixed, norm_mul, norm_pow, norm_star, ← pow_add]
  rw [Nat.mul_comm 2 (a + b), pow_mul]
  nlinarith [sq_nonneg (‖z‖ ^ (a + b) - 1)]

private theorem integral_mixed_diag (a : ℕ) :
    (∫ z, mixed a a z ∂complexGaussian) = (a.factorial : ℂ) := by
  have h := (scalarGaussian_weighted_qr_moment a 0 (by positivity)).2
  rw [show (a : ℝ) + 1 + 0 = (a : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial] at h
  rw [show mixed a a = (fun z : ℂ ↦ ((scalarQRMoment a 0 z : ℝ) : ℂ)) by
    funext z
    rw [mixed, ← mul_pow]
    change (conj z * z) ^ a = _
    rw [Complex.conj_mul']
    simp [scalarQRMoment, norm_pow, ← pow_mul, Nat.mul_comm]]
  rw [integral_complex_ofReal, h]
  norm_cast

private theorem integral_mixed_right (a k : ℕ) :
    (∫ z, mixed a (a + (k + 1)) z ∂complexGaussian) = 0 := by
  let t : ℝ := Real.pi / (k + 1 : ℕ)
  let u : ℂ := exp ((t : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I t
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hup : u ^ (k + 1) = -1 := by
    dsimp only [u]
    rw [← exp_nat_mul, ← exp_pi_mul_I]
    congr 1
    push_cast [t]
    field_simp
  have hone : star u * u = 1 := by
    change conj u * u = 1
    rw [conj_mul', hu]
    norm_num
  have hflip (z : ℂ) :
      mixed a (a + (k + 1)) (unitRotation u hu z) = - mixed a (a + (k + 1)) z := by
    change mixed a (a + (k + 1)) (u * z) = - mixed a (a + (k + 1)) z
    simp only [mixed, star_mul, mul_pow, pow_add, mul_comm (star z) (star u)]
    calc
      _ = (star u * u) ^ a * u ^ (k + 1) * ((star z) ^ a * (z ^ a * z ^ (k + 1))) := by
        rw [mul_pow]
        ring
      _ = _ := by rw [hone, one_pow, hup]; ring
  have h := (complexGaussian_rotation u hu).integral_comp
    (unitRotation u hu).toHomeomorph.measurableEmbedding (mixed a (a + (k + 1)))
  simp_rw [hflip] at h
  rw [integral_neg] at h
  exact CharZero.neg_eq_self_iff.mp h

/-- Gaussian monomials are orthogonal, with the exact Fock factorial normalization. -/
theorem gaussian_mixed_monomial (a b : ℕ) :
    Integrable (mixed a b) complexGaussian ∧
    (∫ z, mixed a b z ∂complexGaussian) = if a = b then (a.factorial : ℂ) else 0 := by
  refine ⟨mixed_integrable a b, ?_⟩
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    simpa [Nat.add_assoc, ite_eq_right (Nat.ne_of_lt h)] using integral_mixed_right a k
  · simpa using integral_mixed_diag a
  · have hs : mixed a b = (fun z ↦ conj (mixed b a z)) := by
      funext z
      change conj z ^ a * z ^ b = conj (conj z ^ b * z ^ a)
      simp [mul_comm]
    rw [hs, integral_conj, ite_eq_right h.ne']
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.add_assoc, integral_mixed_right]
    simp

end RelativeFock
