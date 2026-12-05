import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory

namespace LiuFirstLiftUnfold

/-- Periodization over a countable lattice. The absolute integrability needed to
interchange the sum and integral follows from the fundamental-domain formula for
the nonnegative norm on the ambient group. -/
theorem integral_periodization {Γ G : Type*} [Group Γ] [Countable Γ]
    [MulAction Γ G] [MeasurableSpace G] [MeasurableConstSMul Γ G]
    {μ : Measure G} [SMulInvariantMeasure Γ G μ] {D : Set G}
    (hD : IsFundamentalDomain Γ D μ) {f : G → ℂ} (hf : Integrable f μ) :
    (∫ g in D, ∑' δ : Γ, f (δ • g) ∂μ) = ∫ g, f g ∂μ := by
  rw [hD.integral_eq_tsum'' f hf, integral_tsum]
  · exact fun δ => (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_smul δ μ).quasiMeasurePreserving).restrict
  · rw [← hD.lintegral_eq_tsum'' (fun g => ‖f g‖ₑ)]
    exact ne_of_lt hf.hasFiniteIntegral

/-- An integrable majorant for the absolute graph sum on the source
fundamental domain proves that the coefficient itself is in L¹ on the
ambient group. -/
theorem integrable_of_absolute_periodization {Γ G : Type*} [Group Γ] [Countable Γ]
    [MulAction Γ G] [MeasurableSpace G] [MeasurableConstSMul Γ G]
    {μ : Measure G} [SMulInvariantMeasure Γ G μ] {D : Set G}
    (hD : IsFundamentalDomain Γ D μ) {f : G → ℂ} (hf : Measurable f)
    (hGraph : (∫⁻ g in D, ∑' δ : Γ, ‖f (δ • g)‖ₑ ∂μ) < ⊤) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  change (∫⁻ g, ‖f g‖ₑ ∂μ) < ⊤
  rw [hD.lintegral_eq_tsum'' (fun g => ‖f g‖ₑ), ← lintegral_tsum]
  · exact hGraph
  · exact fun δ => (hf.comp (measurable_const_smul δ)).enorm.aemeasurable

section

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {Γ : Subgroup G} [Countable Γ]
  {μ : Measure G} [Measure.IsMulLeftInvariant μ]
  {D : Set G}

/-- The inner source integration of Liu §40.2.1. Specialize `Γ` to the
rational points, `G` to the adelic points, `y` to the right-hand source form,
and `k` to the original oscillator matrix coefficient. The quotient integral
uses the restriction to the given fundamental domain, with counting measure on
`Γ`. The left test is absent from this step and needs no finite-level invariance. -/
theorem unfold_first_lift_source_slice (hD : IsFundamentalDomain Γ D μ)
    (k y : G → ℂ) (hy : ∀ (δ : Γ) (g : G), y ((δ : G) * g) = y g)
    (g' : G) (hslice : Integrable (fun a => k a * y (g' * a)) μ) :
    (∫ g in D, ∑' δ : Γ, k (g'⁻¹ * ((δ : G) * g)) * y g ∂μ) =
      ∫ a, k a * y (g' * a) ∂μ := by
  have hf : Integrable (fun q => k (g'⁻¹ * q) * y q) μ := by
    simpa [← mul_assoc] using hslice.comp_mul_left g'⁻¹
  calc
    (∫ g in D, ∑' δ : Γ, k (g'⁻¹ * ((δ : G) * g)) * y g ∂μ) =
        ∫ g in D, ∑' δ : Γ, (fun q => k (g'⁻¹ * q) * y q) (δ • g) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      refine tsum_congr fun δ => ?_
      change _ = k (g'⁻¹ * ((δ : G) * g)) * y ((δ : G) * g)
      rw [hy δ g]
    _ = ∫ q, k (g'⁻¹ * q) * y q ∂μ := integral_periodization hD hf
    _ = ∫ a, k a * y (g' * a) ∂μ := by
      simpa [← mul_assoc] using
        (integral_mul_left_eq_self (μ := μ) (fun a => k a * y (g' * a)) g'⁻¹)

/-- The tested graph integral is the integral of the coefficient against the
source Petersson correlation. `xbar` is the conjugated left test. The target
volume multiplying this graph integral comes from the pointwise doubled
theta identity, before either source integration. -/
theorem unfold_first_lift_source [SigmaFinite μ] (hD : IsFundamentalDomain Γ D μ)
    (k xbar y : G → ℂ) (hy : ∀ (δ : Γ) (g : G), y ((δ : G) * g) = y g)
    (hslice : ∀ᵐ g' ∂μ.restrict D, Integrable (fun a => k a * y (g' * a)) μ)
    (hF : Integrable (fun z : G × G => k z.2 * (xbar z.1 * y (z.1 * z.2)))
      ((μ.restrict D).prod μ)) :
    (∫ g' in D, xbar g' * (∫ g in D,
      ∑' δ : Γ, k (g'⁻¹ * ((δ : G) * g)) * y g ∂μ) ∂μ) =
      ∫ a, k a * (∫ g' in D, xbar g' * y (g' * a) ∂μ) ∂μ := by
  calc
    _ = ∫ g' in D, ∫ a, k a * (xbar g' * y (g' * a)) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hslice] with g' hg'
      rw [unfold_first_lift_source_slice hD k y hy g' hg', ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ac_rfl)
    _ = ∫ a, ∫ g' in D, k a * (xbar g' * y (g' * a)) ∂μ ∂μ :=
      integral_integral_swap hF
    _ = _ := by simp only [integral_const_mul]

/-- On a compact source quotient the right-hand form is bounded. For such a
form and an integrable oscillator coefficient, both integrability hypotheses
in the source unfolding follow from a product majorant. -/
theorem unfold_first_lift_of_integrable_coefficient [SigmaFinite μ] [MeasurableMul₂ G]
    (hD : IsFundamentalDomain Γ D μ)
    (k xbar y : G → ℂ) (hy : ∀ (δ : Γ) (g : G), y ((δ : G) * g) = y g)
    (hmk : Measurable k) (hmx : Measurable xbar) (hmy : Measurable y)
    (hk : Integrable k μ) (hx : Integrable xbar (μ.restrict D))
    {C : ℝ} (hC : ∀ g, ‖y g‖ ≤ C) :
    (∫ g' in D, xbar g' *
        (∫ g in D, ∑' δ : Γ, k (g'⁻¹ * ((δ : G) * g)) * y g ∂μ) ∂μ) =
      ∫ a, k a * (∫ g' in D, xbar g' * y (g' * a) ∂μ) ∂μ := by
  refine unfold_first_lift_source hD k xbar y hy (Filter.Eventually.of_forall fun g' => ?_) ?_
  · apply (hk.norm.mul_const C).mono'
    · exact (hmk.mul (hmy.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun a => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC (g' * a)) (norm_nonneg _)
  · apply ((hx.norm.mul_const C).mul_prod hk.norm).mono'
    · exact ((hmk.comp measurable_snd).mul
        ((hmx.comp measurable_fst).mul (hmy.comp (measurable_fst.mul measurable_snd)))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => by
        simp only [norm_mul]
        calc
          _ ≤ ‖k z.2‖ * (‖xbar z.1‖ * C) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC (z.1 * z.2)) (norm_nonneg _))
              (norm_nonneg _)
          _ = (‖xbar z.1‖ * C) * ‖k z.2‖ := mul_comm _ _

/-- Once the evaluated doubled theta kernel is the rational graph sum, its
two source integrations give the first-lift convolution. Keep the target
quotient volume as a separate factor. -/
theorem first_lift_pairing_after_graph_evaluation [SigmaFinite μ] [MeasurableMul₂ G]
    (hD : IsFundamentalDomain Γ D μ)
    (k xbar y : G → ℂ) (hy : ∀ (δ : Γ) (g : G), y ((δ : G) * g) = y g)
    (hmk : Measurable k) (hmx : Measurable xbar) (hmy : Measurable y)
    (hk : Integrable k μ) (hx : Integrable xbar (μ.restrict D))
    {C : ℝ} (hC : ∀ g, ‖y g‖ ≤ C)
    (doubledKernel : G → G → ℂ) (targetVolume : ℂ)
    (hGraph : ∀ g' g, doubledKernel g' g =
      targetVolume * ∑' δ : Γ, k (g'⁻¹ * ((δ : G) * g))) :
    (∫ g' in D, xbar g' * (∫ g in D, doubledKernel g' g * y g ∂μ) ∂μ) =
      targetVolume * ∫ a, k a * (∫ g' in D, xbar g' * y (g' * a) ∂μ) ∂μ := by
  rw [← unfold_first_lift_of_integrable_coefficient hD k xbar y hy hmk hmx hmy hk hx hC,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g' => ?_)
  simp_rw [hGraph, mul_assoc, ← tsum_mul_right, integral_const_mul]
  rw [mul_left_comm]

end

end LiuFirstLiftUnfold

#print axioms LiuFirstLiftUnfold.integral_periodization
#print axioms LiuFirstLiftUnfold.integrable_of_absolute_periodization
#print axioms LiuFirstLiftUnfold.unfold_first_lift_source_slice
#print axioms LiuFirstLiftUnfold.unfold_first_lift_source
#print axioms LiuFirstLiftUnfold.unfold_first_lift_of_integrable_coefficient
#print axioms LiuFirstLiftUnfold.first_lift_pairing_after_graph_evaluation
