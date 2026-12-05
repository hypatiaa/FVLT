import SplitPivotNull

/-! Ambient product Haar in the coordinates of a split norm pivot. -/

open MeasureTheory MeasureTheory.Measure Set Function
open scoped BigOperators

namespace Liu.SplitPivotNull

variable {K : Type*} [MeasurableSpace K]

/-- Keep the whole vector and put the omitted covector coordinate last. -/
def ambientChart {n : ℕ} (i : Fin (n + 1)) (z : Point K (n + 1)) : Parameter K n × K :=
  ((z.1, i.removeNth z.2), z.2 i)

/-- The coordinate deletion is a measurable equivalence. Its inverse puts the
final scalar back at position `i`. -/
def ambientChartEquiv {n : ℕ} (i : Fin (n + 1)) : Point K (n + 1) ≃ᵐ Parameter K n × K :=
  ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ => K) i)).trans <|
    ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm

theorem ambientChartEquiv_apply {n : ℕ} (i : Fin (n + 1)) (z : Point K (n + 1)) :
    ambientChartEquiv i z = ambientChart i z := rfl

theorem ambientChartEquiv_symm_apply {n : ℕ} (i : Fin (n + 1)) (p : Parameter K n × K) :
    (ambientChartEquiv i).symm p = (p.1.1, i.insertNth p.2 p.1.2) := rfl

/-- The ambient Haar of a split model, in the vector and covector bases. -/
noncomputable def ambientHaar (μ : Measure K) (m : ℕ) : Measure (Point K m) :=
  (Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)

variable (μ : Measure K) [SigmaFinite μ]

theorem measurePreserving_ambientChart {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (ambientChart i) (ambientHaar μ (n + 1))
      ((parameterHaar μ n).prod μ) := by
  let πV := Measure.pi fun _ : Fin (n + 1) => μ
  let πF := Measure.pi fun _ : Fin n => μ
  have hsplit := (MeasurePreserving.id πV).prod
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i)
  have hswap := (MeasurePreserving.id πV).prod (Measure.measurePreserving_swap (μ := μ) (ν := πF))
  have hassoc := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc πV πF μ)
  exact hassoc.comp (hswap.comp hsplit)

/-- Restrict the vector Haar to the nonzero-pivot domain before adjoining the two
independent covector Haar factors. -/
theorem measurePreserving_liveAmbientChart [NontriviallyNormedField K] [BorelSpace K]
    {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (ambientChart i)
      ((ambientHaar μ (n + 1)).restrict {z | z.1 i ≠ 0})
      (((Measure.pi fun _ : Fin (n + 1) => μ).restrict {x | x i ≠ 0}).prod
        (Measure.pi fun _ : Fin n => μ) |>.prod μ) := by
  let live : Set (Fin (n + 1) → K) := {x | x i ≠ 0}
  let target : Set (Parameter K n × K) := (live ×ˢ univ) ×ˢ univ
  have hlive : MeasurableSet live := ((measurable_pi_apply i) (measurableSet_singleton 0)).compl
  have htarget : MeasurableSet target := (hlive.prod MeasurableSet.univ).prod MeasurableSet.univ
  have hpre : ambientChart i ⁻¹' target = {z | z.1 i ≠ 0} := by
    ext z
    simp [ambientChart, target, live]
  have h := (measurePreserving_ambientChart μ i).restrict_preimage htarget
  rw [hpre, parameterHaar, ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.restrict_prod_eq_prod_univ] at h
  exact h

variable [NontriviallyNormedField K]

/-- The transported split norm is affine in the last, solved scalar. -/
def chartNorm {n : ℕ} (i : Fin (n + 1)) (p : Parameter K n × K) : K :=
  p.1.1 i * p.2 + remainder i p.1

omit [MeasurableSpace K] in
theorem chartNorm_ambientChart {n : ℕ} (i : Fin (n + 1)) (z : Point K (n + 1)) :
    chartNorm i (ambientChart i z) = pairing z := by
  unfold pairing
  rw [← Fin.add_sum_removeNth i]
  rfl

omit [MeasurableSpace K] in
theorem ambientChart_solveY {n : ℕ} (i : Fin (n + 1)) (β : K) (p : Parameter K n) :
    ambientChart i (solveY i β p) = (p, (β - remainder i p) / p.1 i) := by
  rcases p with ⟨x, y⟩
  simp [ambientChart, solveY]

variable [BorelSpace K] [SecondCountableTopology K]

theorem measurable_chartNorm {n : ℕ} (i : Fin (n + 1)) :
    Measurable (chartNorm i : Parameter K n × K → K) := by
  have hsum : Measurable (fun p : Parameter K n × K => remainder i p.1) := by
    refine Finset.measurable_sum _ fun _ _ => ?_
    exact ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)).mul
      ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
  exact (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).mul measurable_snd).add hsum

/-- The same coordinate map transports an ambient norm shell on the live pivot
domain to the affine norm shell of the independent product measures. -/
theorem measurePreserving_liveAmbientChart_normShell {n : ℕ} (i : Fin (n + 1))
    (I : Set K) (hI : MeasurableSet I) :
    MeasurePreserving (ambientChart i)
      (((ambientHaar μ (n + 1)).restrict {z | z.1 i ≠ 0}).restrict (pairing ⁻¹' I))
      ((((Measure.pi fun _ : Fin (n + 1) => μ).restrict {x | x i ≠ 0}).prod
        (Measure.pi fun _ : Fin n => μ) |>.prod μ).restrict (chartNorm i ⁻¹' I)) := by
  have hpre : ambientChart i ⁻¹' (chartNorm i ⁻¹' I) = pairing ⁻¹' I := by
    ext z
    simp only [mem_preimage, chartNorm_ambientChart]
  have h := (measurePreserving_liveAmbientChart μ i).restrict_preimage (measurable_chartNorm i hI)
  rw [hpre] at h
  exact h

#print axioms measurePreserving_liveAmbientChart_normShell

end Liu.SplitPivotNull
