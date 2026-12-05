import SplitNormGauge

/-! Nonnegative disintegration on a live pivot, with no integrability restriction
on the test. This permits comparison of whole chart measures. -/

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal

namespace Liu.PivotGlue

variable {K X : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [MeasurableSpace X]

open Liu.FloorHaar Liu.WeightedHaar

set_option linter.overlappingInstances false in
/-- An arbitrary nonnegative test disintegrates by the inverse-pivot Haar gauges. -/
theorem lintegral_disintegrate_splitFibreGauge
    (μX : Measure X) [SFinite μX] (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (a : X → Kˣ) (b : X → K)
    (ha : Measurable fun x => (a x : K)) (hb : Measurable b)
    (hd : Measurable fun x => distribHaarChar K (a x)⁻¹)
    (F : X × K → ℝ≥0∞) (hF : Measurable F) (I : Set K) (hI : MeasurableSet I) :
    (∫⁻ z in (fun z : X × K => (a z.1 : K) * z.2 + b z.1) ⁻¹' I, F z ∂μX.prod μ) =
      ∫⁻ s in I, (∫⁻ z, F z ∂splitFibreGauge μX a b s) ∂μ := by
  let Q (z : X × K) := (a z.1 : K) * z.2 + b z.1
  let d (x : X) : ℝ≥0∞ := distribHaarChar K (a x)⁻¹
  let J (z : X × K) := (Q ⁻¹' I).indicator F z
  let L (z : X × K) := d z.1 * F (solve a b z.2 z.1)
  have hQ : Measurable Q := ((ha.comp measurable_fst).mul measurable_snd).add
    (hb.comp measurable_fst)
  have hJ : Measurable J := hF.indicator (hQ hI)
  have hsolve : Measurable (fun z : X × K => solve a b z.2 z.1) :=
    measurable_fst.prodMk ((measurable_snd.sub (hb.comp measurable_fst)).div
      (ha.comp measurable_fst))
  have hdm : Measurable d := hd.coe_nnreal_ennreal
  have hL : Measurable L := (hdm.comp measurable_fst).mul (hF.comp hsolve)
  have hslice (s : K) : Measurable (solve a b s) :=
    hsolve.comp (measurable_id.prodMk measurable_const)
  have hs (s : K) :
      (∫⁻ z, F z ∂splitFibreGauge μX a b s) = ∫⁻ x, L (x, s) ∂μX := by
    rw [splitFibreGauge, lintegral_map hF (hslice s)]
    change (∫⁻ x, (F ∘ solve a b s) x ∂μX.withDensity d) = _
    exact lintegral_withDensity_eq_lintegral_mul _ hdm (hF.comp (hslice s))
  change (∫⁻ z in Q ⁻¹' I, F z ∂μX.prod μ) =
    ∫⁻ s in I, (∫⁻ z, F z ∂splitFibreGauge μX a b s) ∂μ
  simp_rw [hs]
  rw [← lintegral_indicator (hQ hI), lintegral_prod _ hJ.aemeasurable]
  rw [← lintegral_prod_symm _ hL.aemeasurable, lintegral_prod _ hL.aemeasurable]
  apply lintegral_congr
  intro x
  let f (u : K) := (a x : K) * u + b x
  have hf : Measurable f := by unfold f; fun_prop
  have hj : ∀ u : K, (Q ⁻¹' I).indicator F (x,u) =
      (f ⁻¹' I).indicator (fun u => F (x,u)) u := by
    intro u
    by_cases h : f u ∈ I <;> simp [Q, f, show Q (x,u) = f u from rfl, h]
  change (∫⁻ u, (Q ⁻¹' I).indicator F (x,u) ∂μ) = _
  simp_rw [hj]
  rw [lintegral_indicator (hf hI)]
  have hFx : Measurable (fun u : K => F (x,u)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hFs : Measurable (fun s : K => F (solve a b s x)) :=
    hF.comp (hsolve.comp (measurable_const.prodMk measurable_id))
  rw [affine_lintegral_cylinder μ (a x) (b x) _ hFx I hI]
  change _ = ∫⁻ s in I, d x * F (solve a b s x) ∂μ
  rw [lintegral_const_mul _ hFs]
  rfl

#print axioms lintegral_disintegrate_splitFibreGauge

set_option linter.overlappingInstances false in
/-- If normalization acts on the free coordinates by a map preserving the weighted
parameter measure, the mass of the normalized shell is its norm-value mass times
the target chart gauge. The equality is on the entire chart measure. -/
theorem map_normShell_eq_smul_splitFibreGauge
    (μX : Measure X) [SFinite μX] (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (a : X → Kˣ) (b : X → K)
    (ha : Measurable fun x => (a x : K)) (hb : Measurable b)
    (hd : Measurable fun x => distribHaarChar K (a x)⁻¹)
    (I : Set K) (hI : MeasurableSet I) (β : K)
    (normalize : X × K → X × K) (hn : Measurable normalize)
    (scale : K → X → X)
    (hscale : ∀ s ∈ I, MeasurePreserving (scale s)
      (μX.withDensity fun x => (distribHaarChar K (a x)⁻¹ : ℝ≥0∞))
      (μX.withDensity fun x => (distribHaarChar K (a x)⁻¹ : ℝ≥0∞)))
    (hcomp : ∀ s ∈ I, ∀ x, normalize (solve a b s x) = solve a b β (scale s x)) :
    Measure.map normalize ((μX.prod μ).restrict
      ((fun z : X × K => (a z.1 : K) * z.2 + b z.1) ⁻¹' I)) =
      μ I • splitFibreGauge μX a b β := by
  apply (Measure.ext_iff_lintegral _).2
  intro F hF
  rw [lintegral_map hF hn, lintegral_smul_measure]
  change (∫⁻ z in (fun z : X × K => (a z.1 : K) * z.2 + b z.1) ⁻¹' I,
    (F ∘ normalize) z ∂μX.prod μ) = μ I * ∫⁻ z, F z ∂splitFibreGauge μX a b β
  rw [lintegral_disintegrate_splitFibreGauge μX μ a b ha hb hd _ (hF.comp hn) I hI]
  have hsolve (s : K) : Measurable (solve a b s) :=
    measurable_id.prodMk ((measurable_const.sub hb).div ha)
  have hconst : ∀ s ∈ I, (∫⁻ z, (F ∘ normalize) z ∂splitFibreGauge μX a b s) =
      ∫⁻ z, F z ∂splitFibreGauge μX a b β := by
    intro s hs
    rw [splitFibreGauge, lintegral_map (hF.comp hn) (hsolve s),
      splitFibreGauge, lintegral_map hF (hsolve β)]
    simp only [Function.comp_apply, hcomp s hs]
    let d (x : X) : ℝ≥0∞ := distribHaarChar K (a x)⁻¹
    change (∫⁻ x, (F ∘ solve a b β) (scale s x) ∂μX.withDensity d) =
      ∫⁻ x, (F ∘ solve a b β) x ∂μX.withDensity d
    rw [← lintegral_map (hF.comp (hsolve β)) (hscale s hs).measurable, (hscale s hs).map_eq]
  rw [setLIntegral_congr_fun hI hconst, lintegral_const, restrict_apply_univ, mul_comm]

#print axioms map_normShell_eq_smul_splitFibreGauge

end Liu.PivotGlue
