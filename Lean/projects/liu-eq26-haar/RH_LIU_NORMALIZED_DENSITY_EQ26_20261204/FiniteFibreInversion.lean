import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic

/-! Finite norm density from weighted shrinking cylinders. The dual-box calculation is
isolated as the orthogonality of the two measured local lattices. -/

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace Liu.NormalizedDensity

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]

/-- For an absolutely integrable finite Fourier transform, enlarging skew boxes recovers
the unrestricted frequency integral. This assertion uses no oscillatory joint integral. -/
theorem tendsto_integral_frequency_boxes (ν : Measure U) (G : U → ℂ) (hG : Integrable G ν)
    (B : ℕ → Set U) (hB : ∀ n, MeasurableSet (B n))
    (hcover : ∀ u, ∀ᶠ n in atTop, u ∈ B n) :
    Tendsto (fun n => ∫ u in B n, G u ∂ν) atTop (𝓝 (∫ u, G u ∂ν)) := by
  simp only [← integral_indicator (hB _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖G u‖)
  · exact Eventually.of_forall fun n => (hG.indicator (hB n)).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun u => by
      by_cases h : u ∈ B n
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _
  · exact hG.norm
  · apply Eventually.of_forall
    intro u
    apply tendsto_const_nhds.congr'
    exact (hcover u).mono fun n hn => (indicator_of_mem hn G).symm

/-- On one dual frequency box, Fourier averaging equals normalized weighted mass in the
corresponding norm-value cylinder. Fubini is used only on a finite frequency box. -/
theorem integral_frequency_box_eq_cylinder (μ : Measure Y) (ν : Measure U)
    (F : Y → ℂ) (phase : U → Y → ℂ) (B : Set U) {C : Set Y} (hC : MeasurableSet C)
    (m : ℂ) [SFinite μ] [SFinite ν]
    (hprod : Integrable (uncurry (fun u y => F y * phase u y)) ((ν.restrict B).prod μ))
    (hdual : ∀ y, (∫ u in B, phase u y ∂ν) = C.indicator (fun _ => m) y) :
    (∫ u in B, (∫ y, F y * phase u y ∂μ) ∂ν) = m * ∫ y in C, F y ∂μ := by
  rw [integral_integral_swap hprod, ← integral_const_mul, ← integral_indicator hC]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change (∫ u in B, F y * phase u y ∂ν) = C.indicator (fun a => m * F a) y
    rw [integral_const_mul, hdual]
    by_cases h : y ∈ C
    · rw [indicator_of_mem h, indicator_of_mem h, mul_comm]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- Continuity of an independently constructed norm-value density is sufficient to recover
its value from normalized mass on shrinking cylinders. -/
theorem tendsto_normalized_cylinder_average {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (valueMeasure : Measure A) (g : A → ℂ) {β : A} (hg : ContinuousAt g β)
    (I : ℕ → Set A) (hI : ∀ n, MeasurableSet (I n))
    (hsmall : ∀ s ∈ 𝓝 β, ∀ᶠ n in atTop, I n ⊆ s)
    (hm : ∀ n, 0 < valueMeasure.real (I n)) (hfin : ∀ n, valueMeasure (I n) < ⊤)
    (hint : ∀ n, IntegrableOn g (I n) valueMeasure) :
    Tendsto (fun n => (valueMeasure.real (I n))⁻¹ • (∫ a in I n, g a ∂valueMeasure))
      atTop (𝓝 (g β)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε' : 0 < ε/2 := half_pos hε
  filter_upwards [hsmall _ (hg (Metric.ball_mem_nhds (g β) hε'))] with n hn
  let m := valueMeasure.real (I n)
  have hm' : 0 < m := hm n
  have : IsFiniteMeasure (valueMeasure.restrict (I n)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfin n⟩
  have hsub : m⁻¹ • (∫ a in I n, g a ∂valueMeasure) - g β =
      m⁻¹ • (∫ a in I n, (g a - g β) ∂valueMeasure) := by
    rw [integral_sub (hint n) (integrable_const (g β)), integral_const, measureReal_restrict_apply_univ,
      smul_sub, smul_smul, inv_mul_cancel₀ hm'.ne', one_smul]
  have hnorm : ‖∫ a in I n, (g a - g β) ∂valueMeasure‖ ≤ (ε/2) * m := by
    rw [show m = (valueMeasure.restrict (I n)).real univ by
      rw [measureReal_restrict_apply_univ]]
    apply norm_integral_le_of_norm_le_const (μ := valueMeasure.restrict (I n))
    filter_upwards [ae_restrict_mem (hI n)] with a ha
    have hclose : dist (g a) (g β) < ε / 2 := hn ha
    rw [dist_eq_norm] at hclose
    exact hclose.le
  change dist (m⁻¹ • (∫ a in I n, g a ∂valueMeasure)) (g β) < ε
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm'.le)]
  calc
    _ ≤ m⁻¹ * ((ε/2) * m) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hm'.le)
    _ = ε/2 := by field_simp
    _ < ε := by linarith

/-- With the inverse-volume frequency factor `m n`, weighted cylinder masses converge to
the density exactly when their common finite Fourier integrals do. In particular an
eventually constant chart value is the value of the unrestricted finite Fourier density. -/
theorem fibre_density_eq_integral_of_cylinder_limit
    (μ : Measure Y) (ν : Measure U) [SFinite μ] [SFinite ν]
    (F : Y → ℂ) (phase : U → Y → ℂ) (B : ℕ → Set U) (C : ℕ → Set Y)
    (m : ℕ → ℂ) (d : ℂ)
    (hB : ∀ n, MeasurableSet (B n)) (hC : ∀ n, MeasurableSet (C n))
    (hcover : ∀ u, ∀ᶠ n in atTop, u ∈ B n)
    (hprod : ∀ n, Integrable (uncurry (fun u y => F y * phase u y))
      ((ν.restrict (B n)).prod μ))
    (hdual : ∀ n y, (∫ u in B n, phase u y ∂ν) = (C n).indicator (fun _ => m n) y)
    (hG : Integrable (fun u => ∫ y, F y * phase u y ∂μ) ν)
    (hchart : Tendsto (fun n => m n * (∫ y in C n, F y ∂μ)) atTop (𝓝 d)) :
    (∫ u, (∫ y, F y * phase u y ∂μ) ∂ν) = d := by
  have hlimit := tendsto_integral_frequency_boxes ν (fun u => ∫ y, F y * phase u y ∂μ)
    hG B hB hcover
  exact tendsto_nhds_unique hlimit (hchart.congr' (Eventually.of_forall fun n =>
    (integral_frequency_box_eq_cylinder μ ν F phase (B n) (hC n) (m n) (hprod n) (hdual n)).symm))

/-- A continuous norm-value density for the marked test agrees with its finite Fourier
integral. The pushforward premise is an equality of weighted cylinder masses in the
actual vector and value Haar measures. -/
theorem fibre_density_eq_fourier_of_pushforward {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] (μ : Measure Y) (ν : Measure U) [SFinite μ] [SFinite ν]
    (valueMeasure : Measure A) (F : Y → ℂ) (phase : U → Y → ℂ) (Q : Y → A)
    (B : ℕ → Set U) (I : ℕ → Set A) (g : A → ℂ) {β : A} (hg : ContinuousAt g β)
    (hB : ∀ n, MeasurableSet (B n)) (hI : ∀ n, MeasurableSet (I n))
    (hQ : Measurable Q) (hcover : ∀ u, ∀ᶠ n in atTop, u ∈ B n)
    (hsmall : ∀ s ∈ 𝓝 β, ∀ᶠ n in atTop, I n ⊆ s)
    (hm : ∀ n, 0 < valueMeasure.real (I n)) (hfin : ∀ n, valueMeasure (I n) < ⊤)
    (hint : ∀ n, IntegrableOn g (I n) valueMeasure)
    (hprod : ∀ n, Integrable (uncurry (fun u y => F y * phase u y))
      ((ν.restrict (B n)).prod μ))
    (hdual : ∀ n y, (∫ u in B n, phase u y ∂ν) =
      (Q ⁻¹' I n).indicator (fun _ => (↑((valueMeasure.real (I n))⁻¹) : ℂ)) y)
    (hG : Integrable (fun u => ∫ y, F y * phase u y ∂μ) ν)
    (hpush : ∀ n, (∫ y in Q ⁻¹' I n, F y ∂μ) = ∫ a in I n, g a ∂valueMeasure) :
    (∫ u, (∫ y, F y * phase u y ∂μ) ∂ν) = g β := by
  refine fibre_density_eq_integral_of_cylinder_limit μ ν F phase B (fun n => Q ⁻¹' I n)
    (fun n => ((valueMeasure.real (I n))⁻¹ : ℝ)) (g β) hB (fun n => hQ (hI n))
    hcover hprod hdual hG ?_
  have hlim := tendsto_normalized_cylinder_average valueMeasure g hg I hI hsmall hm hfin hint
  apply hlim.congr'
  exact Eventually.of_forall fun n => by
    change (valueMeasure.real (I n))⁻¹ • (∫ a in I n, g a ∂valueMeasure) =
      (↑((valueMeasure.real (I n))⁻¹) : ℂ) * (∫ y in Q ⁻¹' I n, F y ∂μ)
    rw [hpush, Complex.real_smul]

#print axioms tendsto_integral_frequency_boxes
#print axioms integral_frequency_box_eq_cylinder
#print axioms tendsto_normalized_cylinder_average
#print axioms fibre_density_eq_integral_of_cylinder_limit
#print axioms fibre_density_eq_fourier_of_pushforward

end Liu.NormalizedDensity
