import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The real norm-fibre factor in Liu, equation (26)

Use Euclidean volume on the underlying real space, the ordinary area
normalization in each complex coordinate. Positive complex rank is written
as `n + 1`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LiuRealNormFibre

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Volume of the sublevel set of the squared norm, with ordinary Euclidean
volume on a real inner-product space of even dimension. -/
theorem measure_sqNorm_le {k : ℕ} (hdim : Module.finrank ℝ E = 2 * k)
    {t : ℝ} (ht : 0 ≤ t) :
    volume {x : E | ‖x‖ ^ 2 ≤ t} =
      ENNReal.ofReal ((Real.pi ^ k / k.factorial) * t ^ k) := by
  have hset : {x : E | ‖x‖ ^ 2 ≤ t} = Metric.closedBall 0 (Real.sqrt t) := by
    ext x
    change ‖x‖ ^ 2 ≤ t ↔ dist x 0 ≤ Real.sqrt t
    rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg t), Real.sq_sqrt ht]
  rw [hset, InnerProductSpace.volume_closedBall_of_dim_even hdim, hdim, pow_mul]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg t), Real.sq_sqrt ht,
    ← ENNReal.ofReal_pow ht, ← ENNReal.ofReal_mul (pow_nonneg ht _), mul_comm]

/-- The primitive for the radial density in complex rank `n + 1`. -/
def ballMass (n : ℕ) (t : ℝ) : ℝ :=
  (Real.pi ^ (n + 1) / (n + 1).factorial) * t ^ (n + 1)

/-- The positive-level norm-fibre density of equation (26). -/
def fibreDensity (n : ℕ) (t : ℝ) : ℝ :=
  (Real.pi ^ (n + 1) / n.factorial) * t ^ n

theorem hasDerivAt_ballMass (n : ℕ) (t : ℝ) :
    HasDerivAt (ballMass n) (fibreDensity n t) t := by
  have h := (hasDerivAt_pow (n + 1) t).const_mul (Real.pi ^ (n + 1) / (n + 1).factorial)
  unfold ballMass fibreDensity
  convert h using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem integral_fibreDensity (n : ℕ) (a b : ℝ) :
    (∫ t in a..b, fibreDensity n t) = ballMass n b - ballMass n a := by
  unfold fibreDensity ballMass
  rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Squared norm takes Euclidean volume to a one-dimensional radial measure. -/
def normDistribution : Measure ℝ :=
  Measure.map (fun x : E => ‖x‖ ^ 2) volume

/-- The density is supported on the positive norm values. -/
def normDensityMeasure (n : ℕ) : Measure ℝ :=
  volume.withDensity ((Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (fibreDensity n t)))

private theorem distribution_Iic (n : ℕ) (hdim : Module.finrank ℝ E = 2 * (n + 1)) (t : ℝ) :
    normDistribution (E := E) (Iic t) =
      if 0 ≤ t then ENNReal.ofReal (ballMass n t) else 0 := by
  rw [normDistribution, Measure.map_apply (by fun_prop) measurableSet_Iic]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    exact measure_sqNorm_le hdim ht
  · rw [ite_eq_right ht]
    have hempty : (fun x : E => ‖x‖ ^ 2) ⁻¹' Iic t = ∅ := by
      ext x
      exact ⟨fun hx => (ht ((sq_nonneg ‖x‖).trans hx)).elim, False.elim⟩
    simp [hempty]

private theorem density_Iic (n : ℕ) (t : ℝ) :
    normDensityMeasure n (Iic t) =
      if 0 ≤ t then ENNReal.ofReal (ballMass n t) else 0 := by
  rw [normDensityMeasure, withDensity_apply _ measurableSet_Iic,
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hset : Ioi (0 : ℝ) ∩ Iic t = Ioc 0 t := rfl
  rw [hset]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    have hc : Continuous (fibreDensity n) := by unfold fibreDensity; fun_prop
    have hi : Integrable (fibreDensity n) (volume.restrict (Ioc 0 t)) :=
      (hc.intervalIntegrable 0 t).1
    rw [← ofReal_integral_eq_lintegral_ofReal hi, ← intervalIntegral.integral_of_le ht,
      integral_fibreDensity, show ballMass n 0 = 0 by simp [ballMass], sub_zero]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (by positivity) (pow_nonneg hu.1.le _)
  · rw [ite_eq_right ht, Ioc_eq_empty (not_lt.mpr (le_of_not_ge ht))]
    simp

/-- The actual pushforward identity for every measurable test of the norm
value. This proves the positive-radius density in equation (26). -/
theorem normDistribution_eq_density (n : ℕ)
    (hdim : Module.finrank ℝ E = 2 * (n + 1)) :
    normDistribution (E := E) = normDensityMeasure n := by
  have hfin (t : ℝ) : normDistribution (E := E) (Iic t) ≠ ∞ := by
    rw [distribution_Iic n hdim]
    split <;> simp
  refine Measure.ext_of_Ioc' _ _
    (fun _ b _ => ne_top_of_le_ne_top (hfin b) (measure_mono Ioc_subset_Iic_self)) ?_
  intro a b hab
  have heq (t : ℝ) : normDistribution (E := E) (Iic t) = normDensityMeasure n (Iic t) :=
    (distribution_Iic n hdim t).trans (density_Iic n t).symm
  rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (hfin a),
    measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (heq a ▸ hfin a), heq a, heq b]

end

end LiuRealNormFibre

#print axioms LiuRealNormFibre.measure_sqNorm_le
#print axioms LiuRealNormFibre.hasDerivAt_ballMass
#print axioms LiuRealNormFibre.integral_fibreDensity
#print axioms LiuRealNormFibre.normDistribution_eq_density
