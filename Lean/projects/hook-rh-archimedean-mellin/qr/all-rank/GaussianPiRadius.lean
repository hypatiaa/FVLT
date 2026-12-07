import GaussianRadius
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace HookRH.Archimedean

private theorem gammaPDF_nat_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    gammaPDF ((n : ℝ) + 1) 1 x =
      ENNReal.ofReal (x ^ n * (Real.exp (-x) / (n.factorial : ℝ))) := by
  rw [gammaPDF_of_nonneg hx, Real.Gamma_nat_eq_factorial, Real.one_rpow,
    show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_natCast]
  congr 1
  ring_nf

private theorem gamma_nat_convolution_integrand (n : ℕ) (t x : ℝ) :
    gammaPDF ((n : ℝ) + 1) 1 x * gammaPDF 1 1 (-x + t) =
      (Icc 0 t).indicator (fun y ↦
        ENNReal.ofReal (y ^ n * (Real.exp (-t) / (n.factorial : ℝ)))) x := by
  by_cases hx : x ∈ Icc 0 t
  · have hxt : 0 ≤ -x + t := by linarith [hx.2]
    have he : Real.exp (-x) * Real.exp (-(-x + t)) = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpdf : gammaPDF 1 1 (-x + t) = ENNReal.ofReal (Real.exp (-(-x + t))) := by
      simp [gammaPDF_of_nonneg hxt]
    rw [indicator_of_mem hx, gammaPDF_nat_one n hx.1, hpdf,
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hx.1 _)
        (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)))]
    congr 1
    calc
      x ^ n * (Real.exp (-x) / (n.factorial : ℝ)) * Real.exp (-(-x + t)) =
          x ^ n * ((Real.exp (-x) * Real.exp (-(-x + t))) / (n.factorial : ℝ)) := by
            ring
      _ = _ := by rw [he]
  · rw [indicator_of_notMem hx]
    by_cases hx0 : 0 ≤ x
    · have hxt : t < x := lt_of_not_ge (fun h ↦ hx ⟨hx0, h⟩)
      rw [gammaPDF_of_neg (by linarith : -x + t < 0), mul_zero]
    · rw [gammaPDF_of_neg (lt_of_not_ge hx0), zero_mul]

/-- Adding an independent shape-one, rate-one Gamma variable increases the natural
shape parameter by one. -/
theorem map_add_gamma_nat_prod_gamma_one (n : ℕ) :
    Measure.map (fun p : ℝ × ℝ ↦ p.1 + p.2)
      ((gammaMeasure ((n : ℝ) + 1) 1).prod (gammaMeasure 1 1)) =
      gammaMeasure (((n + 1 : ℕ) : ℝ) + 1) 1 := by
  change (gammaMeasure ((n : ℝ) + 1) 1).conv (gammaMeasure 1 1) =
    gammaMeasure (((n + 1 : ℕ) : ℝ) + 1) 1
  have hpdf (a : ℝ) : Measurable (gammaPDF a 1) :=
    (measurable_gammaPDFReal a 1).ennreal_ofReal
  unfold gammaMeasure
  rw [conv_withDensity_eq_lconvolution (hpdf _) (hpdf 1)]
  congr 1
  funext t
  change (∫⁻ x : ℝ, gammaPDF ((n : ℝ) + 1) 1 x * gammaPDF 1 1 (-x + t)) =
    gammaPDF (((n + 1 : ℕ) : ℝ) + 1) 1 t
  simp_rw [gamma_nat_convolution_integrand]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases ht : 0 ≤ t
  · let c := Real.exp (-t) / (n.factorial : ℝ)
    have hcont : Continuous (fun x : ℝ ↦ x ^ n * c) :=
      (continuous_id.pow n).mul continuous_const
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ n * c) (Icc 0 t) :=
      hcont.continuousOn.integrableOn_Icc
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc 0 t)] fun x ↦ x ^ n * c := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
      exact mul_nonneg (pow_nonneg hx.1 _) (by dsimp [c]; positivity)
    change (∫⁻ x in Icc 0 t, ENNReal.ofReal (x ^ n * c)) =
      gammaPDF (((n + 1 : ℕ) : ℝ) + 1) 1 t
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, gammaPDF_nat_one (n + 1) ht]
    congr 1
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    unfold c
    rw [div_mul_div_comm]
    ring
  · rw [Icc_eq_empty ht, gammaPDF_of_neg (lt_of_not_ge ht)]
    simp

end HookRH.Archimedean

namespace RelativeFock

open HookRH.Archimedean

local instance : IsProbabilityMeasure complexGaussian := complexGaussian_probability

private theorem measurable_sqnorm_sum {ι : Type*} [Fintype ι] :
    Measurable (fun x : ι → ℂ ↦ ∑ i, ‖x i‖ ^ 2) :=
  Finset.measurable_sum _ fun i _ ↦ squaredRadius_measurable.comp (measurable_pi_apply i)

/-- The squared norm of a vector of independent standard complex Gaussian coordinates
has unit rate and Gamma shape equal to its positive dimension. -/
theorem gaussianPi_squaredRadius_map (n : ℕ) :
    Measure.map (fun x : Fin (n + 1) → ℂ ↦ ∑ i, ‖x i‖ ^ 2)
      (Measure.pi (fun _ : Fin (n + 1) ↦ complexGaussian)) =
      gammaMeasure ((n : ℝ) + 1) 1 := by
  induction n with
  | zero =>
    have h := measurePreserving_piUnique (fun _ : Fin 1 ↦ complexGaussian)
    have heq : (fun x : Fin 1 → ℂ ↦ ∑ i, ‖x i‖ ^ 2) =
        squaredRadius ∘ MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℂ) := by
      funext x
      rw [Fin.sum_univ_one]
      rfl
    rw [heq, ← Measure.map_map squaredRadius_measurable h.measurable, h.map_eq]
    simpa using complexGaussian_squaredRadius_map
  | succ n ih =>
    let S (v : Fin (n + 2) → ℂ) : (Fin (n + 1) → ℂ) × ℂ :=
      (fun i ↦ v i.succ, v 0)
    let T : ((Fin (n + 1) → ℂ) × ℂ) → ℝ × ℝ :=
      Prod.map (fun x ↦ ∑ i, ‖x i‖ ^ 2) squaredRadius
    let A : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    have hS : MeasurePreserving S (Measure.pi (fun _ : Fin (n + 2) ↦ complexGaussian))
        ((Measure.pi (fun _ : Fin (n + 1) ↦ complexGaussian)).prod complexGaussian) :=
      measurePreserving_swap.comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ complexGaussian) 0)
    have hT : Measurable T := measurable_sqnorm_sum.prodMap squaredRadius_measurable
    have hA : Measurable A := measurable_fst.add measurable_snd
    have hprod : Measure.map T ((Measure.pi (fun _ : Fin (n + 1) ↦ complexGaussian)).prod complexGaussian) =
        (gammaMeasure ((n : ℝ) + 1) 1).prod (gammaMeasure 1 1) := by
      have h := (Measure.map_prod_map (Measure.pi (fun _ : Fin (n + 1) ↦ complexGaussian))
        complexGaussian measurable_sqnorm_sum squaredRadius_measurable).symm
      simpa only [ih, complexGaussian_squaredRadius_map] using h
    have heq : (fun x : Fin (n + 2) → ℂ ↦ ∑ i, ‖x i‖ ^ 2) = A ∘ (T ∘ S) := by
      funext x
      rw [Fin.sum_univ_succ]
      exact add_comm _ _
    rw [heq, ← Measure.map_map hA (hT.comp hS.measurable), ← Measure.map_map hT hS.measurable,
      hS.map_eq, hprod]
    exact map_add_gamma_nat_prod_gamma_one n

end RelativeFock
