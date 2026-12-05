import Mathlib

/-! Weighted Haar integration on the split Hermitian norm charts of Liu §10.4 and §13.3. -/

open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped Topology NNReal ENNReal

namespace Liu.WeightedHaar

section Affine

variable {K : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Pushforward by the solved affine norm coordinate, in the original additive Haar. -/
theorem map_affine_haar (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] (a : Kˣ) (b : K) :
    Measure.map (fun u : K => (a : K) * u + b) μ =
      (distribHaarChar K a⁻¹) • μ := by
  have hmul : Measure.map (fun u : K => (a : K) * u) μ = DomMulAct.mk a⁻¹ • μ := by
    change Measure.map (fun u : K => (a : K) * u) μ =
      Measure.map (fun u : K => ((DomMulAct.mk a⁻¹)⁻¹ |> DomMulAct.mk.symm) • u) μ
    simp [Units.smul_def]
  have hfac : DomMulAct.mk a⁻¹ • μ = distribHaarChar K a⁻¹ • μ := by
    rw [← addHaarScalarFactor_smul_eq_distribHaarChar μ a⁻¹]
    exact isAddLeftInvariant_eq_smul_of_regular _ _
  have ha : Measurable (fun u : K => (a : K) * u) := measurable_id.const_mul _
  have hb : Measurable (fun u : K => u + b) := measurable_id.add_const _
  change Measure.map ((fun u : K => u + b) ∘ (fun u : K => (a : K) * u)) μ = _
  rw [← Measure.map_map hb ha, hmul, hfac, Measure.map_smul, map_add_right_eq_self]
  exact hb.aemeasurable

/-- On a single affine chart an arbitrary measurable scalar weight is carried through
the change of variables, including the restriction to a norm-value cylinder. -/
theorem affine_weighted_cylinder (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ]
    (a : Kˣ) (b : K) (F : K → ℂ) (hF : Measurable F) (I : Set K) (hI : MeasurableSet I) :
    (∫ u in (fun u : K => (a : K) * u + b) ⁻¹' I, F u ∂μ) =
      (distribHaarChar K a⁻¹ : ℝ) • (∫ s in I, F ((s - b) / (a : K)) ∂μ) := by
  let f (u : K) := (a : K) * u + b
  let g (s : K) := F ((s - b) / (a : K))
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hinv (u : K) : g (f u) = F u := by
    unfold g f
    rw [add_sub_cancel_right, mul_comm (a : K) u, mul_div_cancel_right₀ _ a.ne_zero]
  have hcomp : (fun u => I.indicator g (f u)) = (f ⁻¹' I).indicator F := by
    funext u
    by_cases hu : f u ∈ I
    · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ f ⁻¹' I from hu), hinv]
    · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ f ⁻¹' I from hu)]
  rw [← integral_indicator (hf hI), ← hcomp, ← integral_map hf.aemeasurable
    (hg.indicator hI).aestronglyMeasurable]
  change (∫ s, I.indicator g s ∂Measure.map (fun u : K => (a : K) * u + b) μ) = _
  rw [map_affine_haar μ, ← integral_indicator hI]
  change (∫ s, I.indicator g s ∂(↑(distribHaarChar K a⁻¹) : ℝ≥0∞) • μ) = _
  rw [integral_smul_measure, ENNReal.coe_toReal]

/-- Nonnegative version of the same change of variables, used to justify absolute
integrability of the weighted inverse-coordinate formula. -/
theorem affine_lintegral_cylinder (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ]
    (a : Kˣ) (b : K) (F : K → ℝ≥0∞) (hF : Measurable F) (I : Set K) (hI : MeasurableSet I) :
    (∫⁻ u in (fun u : K => (a : K) * u + b) ⁻¹' I, F u ∂μ) =
      (distribHaarChar K a⁻¹ : ℝ≥0∞) * (∫⁻ s in I, F ((s - b) / (a : K)) ∂μ) := by
  let f (u : K) := (a : K) * u + b
  let g (s : K) := F ((s - b) / (a : K))
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hcomp : (fun u => I.indicator g (f u)) = (f ⁻¹' I).indicator F := by
    funext u
    by_cases hu : f u ∈ I
    · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ f ⁻¹' I from hu)]
      unfold g f
      rw [add_sub_cancel_right, mul_comm (a : K) u, mul_div_cancel_right₀ _ a.ne_zero]
    · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ f ⁻¹' I from hu)]
  rw [← lintegral_indicator (hf hI), ← hcomp, ← lintegral_map (hg.indicator hI) hf]
  change (∫⁻ s, I.indicator g s ∂Measure.map (fun u : K => (a : K) * u + b) μ) = _
  rw [map_affine_haar μ, lintegral_smul_measure, lintegral_indicator hI]
  rfl

end Affine

section Chart

variable {K X : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace X]

/-- The density on the parameter and norm coordinates before integration in the parameters. -/
noncomputable def solvedWeight (a : X → Kˣ) (b : X → K) (F : X × K → ℂ)
    (x : X) (s : K) : ℂ :=
  (distribHaarChar K (a x)⁻¹ : ℝ) • F (x, (s - b x) / (a x : K))

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace X] in
/-- Adjoining the terminal coordinate shifts the residual norm value. It leaves the
pivot and its Haar factor identical to those in the source norm chart. -/
theorem terminal_solvedWeight {W : Type*} (a : X → Kˣ) (b : X → K)
    (F : X × K → W → ℂ) (normOfLast : W → K) (w : W) (c : K) (x : X) :
    solvedWeight a (fun x => b x + normOfLast w) (fun z => F z w) x c =
      solvedWeight a b (fun z => F z w) x (c - normOfLast w) := by
  unfold solvedWeight
  rw [sub_sub, add_comm (normOfLast w) (b x)]

/-- Inverse chart weights are integrable when the original weight is integrable and
the solved weight is measurable. The equality of integrals of the absolute weights
comes from the same affine Haar substitution. -/
theorem integrable_solvedWeight (μX : Measure X)
    (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SFinite μ]
    (a : X → Kˣ) (b : X → K) (F : X × K → ℂ) (hF : Measurable F)
    (I : Set K) (hI : MeasurableSet I)
    (hQ : Measurable (fun z : X × K => (a z.1 : K) * z.2 + b z.1))
    (hFubini : IntegrableOn F ((fun z : X × K => (a z.1 : K) * z.2 + b z.1) ⁻¹' I)
      (μX.prod μ)) (hSolvedMeas : Measurable (uncurry (solvedWeight a b F))) :
    Integrable (uncurry (solvedWeight a b F)) (μX.prod (μ.restrict I)) := by
  let Q (z : X × K) := (a z.1 : K) * z.2 + b z.1
  have hC : MeasurableSet (Q ⁻¹' I) := hQ hI
  refine ⟨hSolvedMeas.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hfinit := hasFiniteIntegral_iff_enorm.mp hFubini.2
  rw [← lintegral_indicator hC] at hfinit
  rw [lintegral_prod _ hSolvedMeas.enorm.aemeasurable,
    lintegral_prod _ (hF.enorm.indicator hC).aemeasurable] at *
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) hfinit
  have hslice : Measurable (fun u : K => (a x : K) * u + b x) := by fun_prop
  have hpre (y : K) : (Q ⁻¹' I).indicator (fun z => ‖F z‖ₑ) (x,y) =
      ((fun u => (a x : K) * u + b x) ⁻¹' I).indicator (fun u => ‖F (x,u)‖ₑ) y := by
    by_cases h : (a x : K) * y + b x ∈ I <;> simp [Q, h]
  simp only [hpre]
  rw [lintegral_indicator (hslice hI), affine_lintegral_cylinder μ (a x) (b x) (fun u => ‖F (x,u)‖ₑ)
    (hF.enorm.comp (measurable_const.prodMk measurable_id)) I hI]
  simp only [uncurry_apply_pair, solvedWeight, enorm_smul]
  have hg : Measurable (fun s : K => ‖F (x, (s - b x) / (a x : K))‖ₑ) := by fun_prop
  rw [lintegral_const_mul _ hg, Real.enorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- On a split pivot chart the original `hpush` cylinder identity follows from the
affine Haar substitution with arbitrary weights. Absolute integrability after the
coordinate change follows from the measurable solved weight and the original integral. -/
theorem split_chart_hpush (μX : Measure X) [SFinite μX]
    (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SFinite μ]
    (a : X → Kˣ) (b : X → K) (F : X × K → ℂ) (hF : Measurable F)
    (I : Set K) (hI : MeasurableSet I)
    (hQ : Measurable (fun z : X × K => (a z.1 : K) * z.2 + b z.1))
    (hFubini : IntegrableOn F ((fun z : X × K => (a z.1 : K) * z.2 + b z.1) ⁻¹' I)
      (μX.prod μ))
    (hSolvedMeas : Measurable (uncurry (solvedWeight a b F))) :
    (∫ z in (fun z : X × K => (a z.1 : K) * z.2 + b z.1) ⁻¹' I, F z ∂μX.prod μ) =
      ∫ s in I, (∫ x, solvedWeight a b F x s ∂μX) ∂μ := by
  let Q (z : X × K) := (a z.1 : K) * z.2 + b z.1
  change (∫ z in Q ⁻¹' I, F z ∂μX.prod μ) = _
  have hC : MeasurableSet (Q ⁻¹' I) := hQ hI
  have hSolved := integrable_solvedWeight μX μ a b F hF I hI hQ hFubini hSolvedMeas
  have hind : Integrable ((Q ⁻¹' I).indicator F) (μX.prod μ) :=
    (integrable_indicator_iff hC).2 hFubini
  rw [← integral_indicator hC, integral_prod _ hind, ← integral_integral_swap hSolved]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have hpre (y : K) : (Q ⁻¹' I).indicator F (x,y) =
        ((fun u => (a x : K) * u + b x) ⁻¹' I).indicator (fun u => F (x,u)) y := by
      by_cases h : (a x : K) * y + b x ∈ I <;> simp [Q, h]
    have hslice : Measurable (fun u : K => (a x : K) * u + b x) := by fun_prop
    simp only [hpre]
    rw [integral_indicator (hslice hI)]
    rw [affine_weighted_cylinder μ (a x) (b x) (fun u => F (x,u))
      (hF.comp (measurable_const.prodMk measurable_id)) I hI]
    simp only [solvedWeight, integral_smul]

variable [TopologicalSpace X]

omit [MeasurableSpace K] [BorelSpace K] in
/-- A compact set of live parameters gives a common neighborhood of the target norm
on which the solved compact step weight is constant in the value coordinate. -/
theorem split_chart_density_eventually_constant (μX : Measure X)
    (a : X → Kˣ) (b : X → K) (F : X × K → ℂ)
    (ha : Continuous (fun x => (a x : K))) (hb : Continuous b)
    (hF : IsLocallyConstant F) (hcompact : HasCompactSupport F) (β : K) :
    ∀ᶠ s in 𝓝 β, (∫ x, solvedWeight a b F x s ∂μX) =
      ∫ x, solvedWeight a b F x β ∂μX := by
  let P := Prod.fst '' tsupport F
  have hP : IsCompact P := hcompact.isCompact.image continuous_fst
  let H (z : X × K) := F (z.1, (z.2 - b z.1) / (a z.1 : K))
  have hsolve : Continuous (fun z : X × K => (z.1, (z.2 - b z.1) / (a z.1 : K))) :=
    continuous_fst.prodMk ((continuous_snd.sub (hb.comp continuous_fst)).div
      (ha.comp continuous_fst) (fun z => (a z.1).ne_zero))
  have hH : IsLocallyConstant H := hF.comp_continuous hsolve
  let E := {z : X × K | H z = H (z.1, β)}
  have hE (x : X) : E ∈ 𝓝 x ×ˢ 𝓝 β := by
    rw [← nhds_prod_eq]
    have hcont : Continuous (fun z : X × K => (z.1, β)) := continuous_fst.prodMk continuous_const
    have hconst := hH.comp_continuous hcont
    filter_upwards [hH.eventually_eq (x,β), hconst.eventually_eq (x,β)] with z hz hβ
    exact hz.trans hβ.symm
  have hcommon : E ∈ 𝓝ˢ P ×ˢ 𝓝 β := hP.mem_nhdsSet_prod_of_forall (fun x _ => hE x)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hcommon
  filter_upwards [hV] with s hs
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have heq : H (x,s) = H (x,β) := by
      by_cases hx : x ∈ P
      · exact hUV ⟨mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hU x hx), hs⟩
      · have hzero (u : K) : F (x,u) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hu
          exact hx ⟨(x,u), hu, rfl⟩
        simp only [H, hzero]
    exact congrArg ((distribHaarChar K (a x)⁻¹ : ℝ) • ·) heq

end Chart

section Split

variable {K : Type*} [Field K] {k : ℕ}

/-- In the split quadratic algebra the Hermitian norm is the pairing between a vector
and its dual. Splitting off the pivot at index zero gives exactly the affine chart. -/
theorem split_norm_pivot (x : Fin (k+1) → K) (y : Fin k → K) (u : K) :
    (∑ i, x i * Fin.cons (α := fun _ => K) u y i) = x 0 * u + ∑ i, x i.succ * y i := by
  rw [Fin.sum_univ_succ]
  rfl

variable [MeasurableSpace K]

omit [Field K] in
/-- Removing a chosen pivot from the split vector product keeps the original product
Haar exactly. The pivot retains one copy of the original scalar Haar. -/
theorem split_pivot_product_measure (μ : Measure K) [SigmaFinite μ] (i : Fin (k+1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => K) i)
      (Measure.pi fun _ : Fin (k+1) => μ) (μ.prod (Measure.pi fun _ : Fin k => μ)) :=
  measurePreserving_piFinSuccAbove (fun _ => μ) i

end Split

#print axioms map_affine_haar
#print axioms affine_weighted_cylinder
#print axioms split_chart_hpush
#print axioms terminal_solvedWeight
#print axioms split_chart_density_eventually_constant
#print axioms split_norm_pivot
#print axioms split_pivot_product_measure

end Liu.WeightedHaar
