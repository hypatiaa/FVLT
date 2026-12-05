import SplitWeightedHaar

/-! The norm-value disintegration as an actual weighted measure on each split pivot chart. -/

open MeasureTheory MeasureTheory.Measure Function Set
open scoped ENNReal NNReal

namespace Liu.FloorHaar

open Liu.WeightedHaar

variable {K X : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace X]

/-- A point in the solved affine fibre over `s`. -/
def solve (a : X → Kˣ) (b : X → K) (s : K) (x : X) : X × K :=
  (x, (s - b x) / (a x : K))

/-- The fibre gauge is the pushforward of the original parameter Haar with the inverse
pivot modulus as its weight. -/
noncomputable def splitFibreGauge (μX : Measure X) (a : X → Kˣ) (b : X → K) (s : K) : Measure (X × K) :=
  Measure.map (solve a b s) (μX.withDensity fun x => (distribHaarChar K (a x)⁻¹ : ℝ≥0∞))

omit [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableSpace X] in
theorem solve_norm_value (a : X → Kˣ) (b : X → K) (s : K) (x : X) :
    (a (solve a b s x).1 : K) * (solve a b s x).2 + b (solve a b s x).1 = s := by
  dsimp [solve]
  rw [mul_comm, div_mul_cancel₀ _ (a x).ne_zero, sub_add_cancel]

/-- The gauge gives zero mass to the complement of the prescribed norm fibre. -/
theorem splitFibreGauge_off_fibre (μX : Measure X) (a : X → Kˣ) (b : X → K) (s : K)
    (hQ : Measurable (fun z : X × K => (a z.1 : K) * z.2 + b z.1))
    (hsolve : Measurable (solve a b s)) :
    splitFibreGauge μX a b s {z | (a z.1 : K) * z.2 + b z.1 ≠ s} = 0 := by
  have hout : MeasurableSet {z : X × K | (a z.1 : K) * z.2 + b z.1 ≠ s} :=
    (hQ (measurableSet_singleton s)).compl
  rw [splitFibreGauge, Measure.map_apply hsolve hout]
  have hpre : solve a b s ⁻¹' {z : X × K | (a z.1 : K) * z.2 + b z.1 ≠ s} = ∅ := by
    ext x
    simp [solve_norm_value]
  rw [hpre, measure_empty]

omit [BorelSpace K] in
/-- Integrating against the actual fibre gauge agrees with the weighted chart density. -/
theorem integral_splitFibreGauge (μX : Measure X) (a : X → Kˣ) (b : X → K) (s : K)
    (hsolve : Measurable (solve a b s)) (hd : Measurable (fun x => distribHaarChar K (a x)⁻¹))
    (F : X × K → ℂ) (hF : Measurable F) :
    (∫ z, F z ∂splitFibreGauge μX a b s) = ∫ x, solvedWeight a b F x s ∂μX := by
  rw [splitFibreGauge, integral_map hsolve.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hd]
  rfl

/-- The original normal-coordinate product measure disintegrates over the actual
split fibre gauges with the given additive norm-value Haar. -/
theorem integral_disintegrate_splitFibreGauge (μX : Measure X) [SFinite μX]
    (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SFinite μ]
    (a : X → Kˣ) (b : X → K) (F : X × K → ℂ) (hF : Measurable F)
    (I : Set K) (hI : MeasurableSet I)
    (hQ : Measurable (fun z : X × K => (a z.1 : K) * z.2 + b z.1))
    (hFubini : IntegrableOn F ((fun z : X × K => (a z.1 : K) * z.2 + b z.1) ⁻¹' I) (μX.prod μ))
    (hsolve : ∀ s, Measurable (solve a b s)) (hd : Measurable (fun x => distribHaarChar K (a x)⁻¹))
    (hSolvedMeas : Measurable (uncurry (solvedWeight a b F))) :
    (∫ z in (fun z : X × K => (a z.1 : K) * z.2 + b z.1) ⁻¹' I, F z ∂μX.prod μ) =
      ∫ s in I, (∫ z, F z ∂splitFibreGauge μX a b s) ∂μ := by
  simp_rw [integral_splitFibreGauge μX a b _ (hsolve _) hd F hF]
  exact split_chart_hpush μX μ a b F hF I hI hQ hFubini hSolvedMeas

omit [BorelSpace K] in
/-- The same pivot weight appears on the terminal and source slices. At fixed last
coordinate the additional norm term changes only the value of the source slice. -/
theorem splitFibreGauge_add_last (μX : Measure X) (a : X → Kˣ) (b : X → K) (s d : K) :
    splitFibreGauge μX a (fun x => b x + d) s = splitFibreGauge μX a b (s - d) := by
  have hsolve : solve a (fun x => b x + d) s = solve a b (s - d) := by
    funext x
    simp [solve, sub_sub, add_comm]
  unfold splitFibreGauge
  rw [hsolve]

#print axioms splitFibreGauge_off_fibre
#print axioms integral_disintegrate_splitFibreGauge
#print axioms splitFibreGauge_add_last

end Liu.FloorHaar
