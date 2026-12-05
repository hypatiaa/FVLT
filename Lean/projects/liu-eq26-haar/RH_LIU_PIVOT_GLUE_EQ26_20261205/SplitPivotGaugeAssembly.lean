import SplitPivotAmbientChart
import SplitPivotNormalized
import SemilocalInvariantHaar

/-! Compare the normalized ambient split orbit measure with the finite indexed
weighted solved-pivot charts. -/

open MeasureTheory MeasureTheory.Measure Set Function Filter
open scoped ENNReal BigOperators

namespace Liu.SplitPivotNull

open Liu.FloorHaar Liu.PivotGlue

variable {K : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- Extend a live pivot coefficient by the unit 1 at the unused zero coordinate. -/
noncomputable def liveCoefficient {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → K) : Kˣ := by
  classical
  exact if h : x i ≠ 0 then Units.mk0 (x i) h else 1

omit [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
theorem liveCoefficient_coe {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → K) (hx : x i ≠ 0) :
    (liveCoefficient i x : K) = x i := by
  simp [liveCoefficient, hx]

omit [LocallyCompactSpace K] in
theorem measurable_liveCoefficient_coe {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun x : Fin (n + 1) → K => (liveCoefficient i x : K)) := by
  classical
  have hm : Measurable (fun x : Fin (n + 1) → K => if x i ≠ 0 then x i else 1) :=
    (measurable_pi_apply i).ite (((measurable_pi_apply i) (measurableSet_singleton 0)).compl)
      measurable_const
  convert hm using 1
  funext x
  by_cases h : x i ≠ 0 <;> simp [liveCoefficient, h]

omit [LocallyCompactSpace K] in
private theorem measurable_chartRemainder {n : ℕ} (i : Fin (n + 1)) :
    Measurable (remainder i : Parameter K n → K) :=
  Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply (i.succAbove j)).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)

set_option linter.overlappingInstances false in
/-- On each indexed chart the split ambient norm-shell measure recovers the
prescribed inverse-pivot gauge with exactly one common scalar of normalization. -/
theorem map_normalized_liveAmbient_eq_gauge {n : ℕ} (μ : Measure K)
    [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ] (i : Fin (n + 1)) (β : K)
    (I : Set K) (hI : MeasurableSet I)
    (hunit : ∀ s ∈ I, ∃ r : Kˣ, (r : K) = β / s ∧ distribHaarChar K r⁻¹ = 1)
    (hd : Measurable fun x : Fin (n + 1) → K => distribHaarChar K (liveCoefficient i x)⁻¹) :
    Measure.map (ambientChart i) (Measure.map (splitShellNormalize β)
      (((ambientHaar μ (n + 1)).restrict {z | z.1 i ≠ 0}).restrict (pairing ⁻¹' I))) =
      μ I • Measure.map (ambientChart i) (gaugeY μ i β) := by
  classical
  let P := ((Measure.pi fun _ : Fin (n + 1) => μ).restrict {x | x i ≠ 0}).prod
    (Measure.pi fun _ : Fin n => μ)
  let Q (z : Parameter K n × K) :=
    (liveCoefficient i z.1.1 : K) * z.2 + remainder i z.1
  let r (z : Parameter K n × K) := β / Q z
  let N (z : Parameter K n × K) := ((z.1.1, fun j => r z * z.1.2 j), r z * z.2)
  let M := ((ambientHaar μ (n + 1)).restrict {z | z.1 i ≠ 0}).restrict (pairing ⁻¹' I)
  have ha := measurable_liveCoefficient_coe (K := K) i
  have hmQ : Measurable Q := (((ha.comp measurable_fst).comp measurable_fst).mul measurable_snd).add
    ((measurable_chartRemainder i).comp measurable_fst)
  have hmN : Measurable N := by
    have hm : Measurable r := measurable_const.div hmQ
    have hx : Measurable (fun z : Parameter K n × K => z.1.1) :=
      measurable_fst.comp measurable_fst
    have hy : Measurable (fun z : Parameter K n × K => fun j : Fin n => r z * z.1.2 j) :=
      measurable_pi_iff.mpr fun j =>
        hm.mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
    exact (hx.prodMk hy).prodMk (hm.mul measurable_snd)
  have hchart := measurePreserving_liveAmbientChart_normShell μ i I hI
  have he := (measurePreserving_ambientChart μ i).measurable
  have hnorm := measurable_splitShellNormalize (ι := Fin (n + 1)) β
  have hLive : MeasurableSet {z : Point K (n + 1) | z.1 i ≠ 0} :=
    (((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton 0)).compl
  have hMA : ∀ᵐ z ∂M, z.1 i ≠ 0 :=
    ae_mono restrict_le_self (ae_restrict_mem hLive)
  have hcomm : ambientChart i ∘ splitShellNormalize β =ᵐ[M] N ∘ ambientChart i := by
    filter_upwards [hMA] with z hz
    have hQ : Q (ambientChart i z) = pairing z := by
      change (liveCoefficient i z.1 : K) * z.2 i + remainder i (z.1, i.removeNth z.2) = _
      rw [liveCoefficient_coe i z.1 hz]
      exact chartNorm_ambientChart i z
    have hzQ : splitShellNorm z = Q (ambientChart i z) := hQ.symm
    change ambientChart i (splitShellNormalize β z) = N (ambientChart i z)
    unfold splitShellNormalize N r
    rw [hzQ]
    rfl
  have hMR : ((P.prod μ).restrict (chartNorm i ⁻¹' I)) = (P.prod μ).restrict (Q ⁻¹' I) := by
    let bad : Set (Fin (n + 1) → K) := {x | x i = 0}
    have hb : MeasurableSet bad := (measurable_pi_apply i) (measurableSet_singleton 0)
    have hb0 : ((Measure.pi fun _ : Fin (n + 1) => μ).restrict {x | x i ≠ 0}) bad = 0 := by
      rw [Measure.restrict_apply hb, show bad ∩ {x | x i ≠ 0} = ∅ by ext x; simp [bad],
        measure_empty]
    have hP : ∀ᵐ p ∂P.prod μ, p.1.1 i ≠ 0 := by
      apply ae_iff.mpr
      unfold P
      rw [show {p : Parameter K n × K | ¬p.1.1 i ≠ 0} =
          (bad ×ˢ (univ : Set (Fin n → K))) ×ˢ (univ : Set K) by ext p; simp [bad],
        Measure.prod_prod, Measure.prod_prod, hb0, zero_mul, zero_mul]
    apply Measure.restrict_congr_set
    filter_upwards [hP] with p hp
    apply propext
    change (chartNorm i p ∈ I ↔ Q p ∈ I)
    unfold Q chartNorm
    rw [liveCoefficient_coe i p.1.1 hp]
  have hRest (s : K) (p : Parameter K n) :
      remainder i (p.1, fun j => s * p.2 j) = s * remainder i p := by
    unfold remainder
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hpush : Measure.map N ((P.prod μ).restrict (Q ⁻¹' I)) =
      μ I • splitFibreGauge P (liveCoefficient i ∘ Prod.fst) (remainder i) β :=
    map_splitPivotNormShell _ μ (liveCoefficient i) ha hd (remainder i) (measurable_chartRemainder i)
      hRest I hI β hunit
  have hG : Measure.map (ambientChart i) (gaugeY μ i β) =
      splitFibreGauge P (liveCoefficient i ∘ Prod.fst) (remainder i) β := by
    have hl : MeasurableSet {x : Fin (n + 1) → K | x i ≠ 0} :=
      ((measurable_pi_apply i) (measurableSet_singleton 0)).compl
    have hP : P = (parameterHaar μ n).restrict {p | p.1 i ≠ 0} := by
      unfold P parameterHaar
      rw [Measure.restrict_prod_eq_prod_univ,
        show ({x : Fin (n + 1) → K | x i ≠ 0} ×ˢ (univ : Set (Fin n → K))) =
          {p : Parameter K n | p.1 i ≠ 0} by ext p; simp]
    have hPae : ∀ᵐ p ∂P, p.1 i ≠ 0 := by
      rw [hP]
      exact ae_restrict_mem (measurable_fst hl)
    let d (p : Parameter K n) : ℝ≥0∞ :=
      if hp : p.1 i ≠ 0 then (distribHaarChar K (Units.mk0 (p.1 i) hp)⁻¹ : ℝ≥0∞) else 0
    let d' (p : Parameter K n) : ℝ≥0∞ := distribHaarChar K (liveCoefficient i p.1)⁻¹
    have hd' : P.withDensity d = P.withDensity d' := by
      apply withDensity_congr_ae
      filter_upwards [hPae] with p hp
      simp [d, d', liveCoefficient, hp]
    have hsolve : ambientChart i ∘ solveY i β =ᵐ[P.withDensity d']
        solve (liveCoefficient i ∘ Prod.fst) (remainder i) β := by
      filter_upwards [(withDensity_absolutelyContinuous P d').ae_le hPae] with p hp
      exact (ambientChart_solveY i β p).trans (by simp [solve, liveCoefficient_coe i p.1 hp])
    unfold gaugeY splitFibreGauge
    rw [Measure.map_map he (measurable_solveY i β)]
    change Measure.map (ambientChart i ∘ solveY i β)
      (((parameterHaar μ n).restrict {p | p.1 i ≠ 0}).withDensity d) = _
    rw [← hP, hd', Measure.map_congr hsolve]
    rfl
  rw [Measure.map_map he hnorm, Measure.map_congr hcomm, ← Measure.map_map hmN he,
    hchart.map_eq, hMR, hpush, hG]

#print axioms map_normalized_liveAmbient_eq_gauge

set_option linter.overlappingInstances false in
/-- Every indexed pivot measure equals the same normalized ambient shell,
with the original additive Haar normalizations. -/
theorem gaugeY_eq_normalizedAmbient {n : ℕ} (μ : Measure K)
    [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ] (i : Fin (n + 1)) (β : K)
    (I : Set K) (hI : MeasurableSet I) (hpos : μ I ≠ 0) (hfin : μ I ≠ ⊤)
    (hunit : ∀ s ∈ I, ∃ r : Kˣ, (r : K) = β / s ∧ distribHaarChar K r⁻¹ = 1)
    (hd : Measurable fun x : Fin (n + 1) → K => distribHaarChar K (liveCoefficient i x)⁻¹) :
    gaugeY μ i β = (μ I)⁻¹ • Measure.map (splitShellNormalize β)
      ((ambientHaar μ (n + 1)).restrict (pairing ⁻¹' I)) := by
  let e := ambientChartEquiv (K := K) i
  have hbad : ambientHaar μ (n + 1) {z | z.1 i = 0} = 0 := by
    rw [show {z : Point K (n + 1) | z.1 i = 0} =
      ((fun x : Fin (n + 1) → K => x i) ⁻¹' {(0 : K)}) ×ˢ
      (univ : Set (Fin (n + 1) → K)) by ext z; simp]
    rw [ambientHaar, Measure.prod_prod,
      Measure.pi_eval_preimage_null _ (measure_singleton (0 : K)), zero_mul]
  have hLive : (ambientHaar μ (n + 1)).restrict {z | z.1 i ≠ 0} =
      ambientHaar μ (n + 1) := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    simpa using hbad
  have hh := map_normalized_liveAmbient_eq_gauge μ i β I hI hunit hd
  rw [hLive, ← Measure.map_smul _
    (measurePreserving_ambientChart μ i).measurable.aemeasurable] at hh
  have he : Function.Injective (Measure.map (ambientChart i : Point K (n + 1) →
      Parameter K n × K)) := by
    intro ν ν' heq
    have hh' := congrArg (Measure.map e.symm) heq
    change Measure.map e.symm (Measure.map e ν) = Measure.map e.symm (Measure.map e ν') at hh'
    rw [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable] at hh'
    change Measure.map (e.symm ∘ e) ν = Measure.map (e.symm ∘ e) ν' at hh'
    simpa using hh'
  rw [he hh, smul_smul, ENNReal.inv_mul_cancel hpos hfin, one_smul]

#print axioms gaugeY_eq_normalizedAmbient

set_option linter.overlappingInstances false in
/-- The indexed gauges agree on the whole split fibre, and consequently on every
overlap, because each live vector-coordinate chart is conull. -/
theorem gaugeY_eq_gaugeY {n : ℕ} (μ : Measure K)
    [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ] (i j : Fin (n + 1)) (β : K)
    (I : Set K) (hI : MeasurableSet I) (hpos : μ I ≠ 0) (hfin : μ I ≠ ⊤)
    (hunit : ∀ s ∈ I, ∃ r : Kˣ, (r : K) = β / s ∧ distribHaarChar K r⁻¹ = 1)
    (hi : Measurable fun x : Fin (n + 1) → K => distribHaarChar K (liveCoefficient i x)⁻¹)
    (hj : Measurable fun x : Fin (n + 1) → K => distribHaarChar K (liveCoefficient j x)⁻¹) :
    gaugeY μ i β = gaugeY μ j β :=
  (gaugeY_eq_normalizedAmbient μ i β I hI hpos hfin hunit hi).trans
    (gaugeY_eq_normalizedAmbient μ j β I hI hpos hfin hunit hj).symm

set_option linter.overlappingInstances false in
/-- The prescribed fixed-norm split gauge supplies local right invariance under
the actual vector–covector action. -/
theorem gaugeY_splitAction_preserving {n : ℕ} (μ : Measure K)
    [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ] (i : Fin (n + 1)) (β : K)
    (I : Set K) (hI : MeasurableSet I) (hpos : μ I ≠ 0) (hfin : μ I ≠ ⊤)
    (hunit : ∀ s ∈ I, ∃ r : Kˣ, (r : K) = β / s ∧ distribHaarChar K r⁻¹ = 1)
    (hd : Measurable fun x : Fin (n + 1) → K => distribHaarChar K (liveCoefficient i x)⁻¹)
    (A : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) :
    MeasurePreserving (splitUnitaryAction A) (gaugeY μ i β) (gaugeY μ i β) := by
  rw [gaugeY_eq_normalizedAmbient μ i β I hI hpos hfin hunit hd]
  have h := splitShellMeasure_preserving μ β I hI A
  refine ⟨h.measurable, ?_⟩
  rw [Measure.map_smul _ h.measurable.aemeasurable]
  exact congrArg ((μ I)⁻¹ • ·) h.map_eq

#print axioms gaugeY_eq_gaugeY
#print axioms gaugeY_splitAction_preserving

end Liu.SplitPivotNull
