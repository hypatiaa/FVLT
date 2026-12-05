import FiniteFibreInversion

/-! The norm-fibre invariance in Liu §10.2, pp. 76–77. Once an ambient coordinate
change preserves the vector Haar measure and the norm map, it preserves the weighted
norm-cylinder integrals. The continuous density then has equal values on the prescribed
fibres where the two chart disintegrations are live. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Liu.FloorHaar

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]

/-- An ambient Haar-preserving equivalence intertwining the two norm maps transports
the integral of a test on every measurable norm cylinder. -/
theorem weighted_norm_cylinder_transport
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y)
    (he : MeasurePreserving e μ ν) (QX : X → A) (QY : Y → A)
    (hQX : Measurable QX) (hQY : Measurable QY)
    (hQ : ∀ x, QY (e x) = QX x) (F : Y → ℂ) {I : Set A} (hI : MeasurableSet I) :
    (∫ x in QX ⁻¹' I, F (e x) ∂μ) = ∫ y in QY ⁻¹' I, F y ∂ν := by
  rw [← integral_indicator (hQX hI), ← integral_indicator (hQY hI)]
  calc
    _ = ∫ x, (QY ⁻¹' I).indicator F (e x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ QX ⁻¹' I
        · have hx' : e x ∈ QY ⁻¹' I := by
            change QY (e x) ∈ I
            rw [hQ x]
            exact hx
          exact (indicator_of_mem hx _).trans (indicator_of_mem hx' _).symm
        · have hx' : e x ∉ QY ⁻¹' I := by
            change QY (e x) ∉ I
            rw [hQ x]
            exact hx
          exact (indicator_of_notMem hx _).trans (indicator_of_notMem hx' _).symm
    _ = _ := he.integral_comp' ((QY ⁻¹' I).indicator F)

variable [TopologicalSpace A]

/-- Compatibility with weighted pushforward on a neighbourhood of `β` makes the
two continuous chart values agree at `β`. The transported test is `F ∘ e`. -/
theorem fibre_density_eq_at_of_ambient_equiv
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y)
    (he : MeasurePreserving e μ ν) (QX : X → A) (QY : Y → A)
    (hQX : Measurable QX) (hQY : Measurable QY)
    (hQ : ∀ x, QY (e x) = QX x) (F : Y → ℂ)
    (valueMeasure : Measure A) (gX gY : A → ℂ) {β : A} {U : Set A} (hU : U ∈ 𝓝 β)
    (hX : ContinuousAt gX β) (hY : ContinuousAt gY β) (I : ℕ → Set A)
    (hI : ∀ n, MeasurableSet (I n))
    (hsmall : ∀ s ∈ 𝓝 β, ∀ᶠ n in atTop, I n ⊆ s)
    (hm : ∀ n, 0 < valueMeasure.real (I n)) (hfin : ∀ n, valueMeasure (I n) < ⊤)
    (hintX : ∀ n, IntegrableOn gX (I n) valueMeasure)
    (hintY : ∀ n, IntegrableOn gY (I n) valueMeasure)
    (hpushX : ∀ s ⊆ U, MeasurableSet s →
      (∫ x in QX ⁻¹' s, F (e x) ∂μ) = ∫ a in s, gX a ∂valueMeasure)
    (hpushY : ∀ s ⊆ U, MeasurableSet s →
      (∫ y in QY ⁻¹' s, F y ∂ν) = ∫ a in s, gY a ∂valueMeasure) :
    gX β = gY β := by
  have hlimX := Liu.NormalizedDensity.tendsto_normalized_cylinder_average
    valueMeasure gX hX I hI hsmall hm hfin hintX
  have hlimY := Liu.NormalizedDensity.tendsto_normalized_cylinder_average
    valueMeasure gY hY I hI hsmall hm hfin hintY
  refine tendsto_nhds_unique hlimX (hlimY.congr' ?_)
  filter_upwards [hsmall U hU] with n hn
  rw [← hpushY (I n) hn (hI n), ← hpushX (I n) hn (hI n),
    weighted_norm_cylinder_transport e he QX QY hQX hQY hQ F (hI n)]

#print axioms weighted_norm_cylinder_transport
#print axioms fibre_density_eq_at_of_ambient_equiv

end Liu.FloorHaar
