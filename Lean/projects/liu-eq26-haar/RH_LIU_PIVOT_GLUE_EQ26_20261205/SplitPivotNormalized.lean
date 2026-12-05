import PivotShellGauge
import TerminalProductHaar

/-! Identify the normalized norm shell with the inverse-modulus gauge on an
actual split affine pivot. All free covector coordinates scale together. -/

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Liu.PivotGlue

open Liu.FloorHaar Liu.WeightedHaar

variable {K Y J : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace Y] [Fintype J]

set_option linter.overlappingInstances false in
/-- Scaling every free coordinate by a unit of Haar modulus one preserves a
product with arbitrary weights on the unchanged coordinates. -/
theorem weighted_free_scaling (μY : Measure Y) (μ : Measure K)
    [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (d : Y → ℝ≥0∞) (hd : Measurable d) (r : Kˣ)
    (hr : distribHaarChar K r⁻¹ = 1) :
    MeasurePreserving (fun p : Y × (J → K) => (p.1, fun j => (r : K) * p.2 j))
      ((μY.prod (Measure.pi fun _ : J => μ)).withDensity (d ∘ Prod.fst))
      ((μY.prod (Measure.pi fun _ : J => μ)).withDensity (d ∘ Prod.fst)) := by
  let g (v : J → K) (j : J) := (r : K) * v j
  let π := Measure.pi fun _ : J => μ
  have hg : Measurable g := measurable_pi_iff.mpr fun j => (measurable_pi_apply j).const_mul _
  have hmp : Measure.map g π = π := by
    rw [show Measure.map g π = (∏ j : J, (distribHaarChar K r⁻¹ : ℝ≥0∞)) • π
      from map_product_scalar_haar (fun _ : J => μ) (fun _ => r)]
    simp [hr]
  have hP : Measurable (Prod.map id g : (Y × (J → K)) → Y × (J → K)) :=
    measurable_id.prodMap hg
  have hh : Measure.map (Prod.map id g : (Y × (J → K)) → Y × (J → K)) (μY.prod π) =
      μY.prod π := by
    rw [← Measure.map_prod_map μY π measurable_id hg, Measure.map_id, hmp]
  have hdm : Measurable (d ∘ Prod.fst : (Y × (J → K)) → ℝ≥0∞) :=
    hd.comp measurable_fst
  refine ⟨hP, (Measure.ext_iff_lintegral _).2 ?_⟩
  intro F hF
  change (∫⁻ p, F p ∂Measure.map (Prod.map id g) ((μY.prod π).withDensity (d ∘ Prod.fst))) =
    ∫⁻ p, F p ∂(μY.prod π).withDensity (d ∘ Prod.fst)
  rw [lintegral_map hF hP]
  change (∫⁻ p, (F ∘ Prod.map id g) p ∂(μY.prod π).withDensity (d ∘ Prod.fst)) =
    ∫⁻ p, F p ∂(μY.prod π).withDensity (d ∘ Prod.fst)
  rw [
    lintegral_withDensity_eq_lintegral_mul _ hdm (hF.comp hP),
    lintegral_withDensity_eq_lintegral_mul _ hdm hF]
  let H (p : Y × (J → K)) := d p.1 * F p
  have hH : Measurable H := hdm.mul hF
  calc
    _ = ∫⁻ p, H (Prod.map id g p) ∂μY.prod π := rfl
    _ = ∫⁻ p, H p ∂Measure.map (Prod.map id g) (μY.prod π) :=
      (lintegral_map hH hP).symm
    _ = _ := by rw [hh]; rfl

variable [SecondCountableTopology K]

set_option linter.overlappingInstances false in
/-- On the norm shell whose ratio to β has modulus one, normalizing the covector
coordinates gives exactly the inverse-modulus gauge of the β fibre, with the
additive norm-shell mass as the common scalar. -/
theorem map_splitPivotNormShell
    (μY : Measure Y) [SFinite μY] (μ : Measure K)
    [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (a : Y → Kˣ) (ha : Measurable (fun x => (a x : K)))
    (hd : Measurable fun x => distribHaarChar K (a x)⁻¹)
    (b : Y × (J → K) → K) (hb : Measurable b)
    (hlinear : ∀ (r : K) (p : Y × (J → K)), b (p.1, fun j => r * p.2 j) = r * b p)
    (I : Set K) (hI : MeasurableSet I) (β : K)
    (hunit : ∀ s ∈ I, ∃ r : Kˣ, (r : K) = β / s ∧ distribHaarChar K r⁻¹ = 1) :
    let P := μY.prod (Measure.pi fun _ : J => μ)
    let Q (z : (Y × (J → K)) × K) := (a z.1.1 : K) * z.2 + b z.1
    let normalize (z : (Y × (J → K)) × K) :=
      ((z.1.1, fun j => (β / Q z) * z.1.2 j), (β / Q z) * z.2)
    Measure.map normalize ((P.prod μ).restrict (Q ⁻¹' I)) =
      μ I • splitFibreGauge P (a ∘ Prod.fst) b β := by
  dsimp only
  let P := μY.prod (Measure.pi fun _ : J => μ)
  let Q (z : (Y × (J → K)) × K) := (a z.1.1 : K) * z.2 + b z.1
  let normalize (z : (Y × (J → K)) × K) :=
    ((z.1.1, fun j => (β / Q z) * z.1.2 j), (β / Q z) * z.2)
  let scale (s : K) (p : Y × (J → K)) := (p.1, fun j => (β / s) * p.2 j)
  have hQ : Measurable Q := (((ha.comp measurable_fst).comp measurable_fst).mul measurable_snd).add
    (hb.comp measurable_fst)
  have hr : Measurable (fun z => β / Q z) := measurable_const.div hQ
  have hg (j : J) :
      Measurable (fun z : (Y × (J → K)) × K => (β / Q z) * z.1.2 j) :=
    hr.mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
  have hn : Measurable normalize :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr hg)).prodMk
      (hr.mul measurable_snd)
  change Measure.map normalize ((P.prod μ).restrict (Q ⁻¹' I)) = _
  refine map_normShell_eq_smul_splitFibreGauge P μ (a ∘ Prod.fst) b (ha.comp measurable_fst)
    hb (hd.comp measurable_fst) I hI β normalize hn scale ?_ ?_
  · intro s hs
    obtain ⟨r, hr', hr₁⟩ := hunit s hs
    have h := weighted_free_scaling (K := K) (J := J) μY μ
      (fun x => (distribHaarChar K (a x)⁻¹ : ℝ≥0∞)) hd.coe_nnreal_ennreal r hr₁
    convert h using 1
    · funext p
      simp only [scale, hr']
    · rfl
    · rfl
  · intro s hs p
    obtain ⟨r, hr', _⟩ := hunit s hs
    have hs0 : s ≠ 0 := by
      intro hn
      exact r.ne_zero (by simp [hr', hn])
    have hQs : Q (solve (a ∘ Prod.fst) b s p) = s :=
      solve_norm_value (a ∘ Prod.fst) b s p
    unfold normalize scale
    rw [hQs]
    apply Prod.ext
    · rfl
    · change (β / s) * ((s - b p) / (a p.1 : K)) =
        (β - b (p.1, fun j => (β / s) * p.2 j)) / (a p.1 : K)
      rw [hlinear]
      have hsr : β / s * s = β := div_mul_cancel₀ _ hs0
      rw [← mul_div_assoc, mul_sub, hsr]

#print axioms weighted_free_scaling
#print axioms map_splitPivotNormShell

end Liu.PivotGlue
