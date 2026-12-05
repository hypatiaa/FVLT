import SplitNormGauge
import TerminalProductHaar

/-! Compare the constructed source and terminal norm gauges before identifying the
whole floor quotient with the assembled marked chart measures. -/

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.FloorHaar

variable {X K V : Type*} [Fintype V] {L : V → Type*}
  [NontriviallyNormedField K] [LocallyCompactSpace K] [MeasurableSpace K] [MeasurableSpace X]
  [∀ v, NontriviallyNormedField (L v)] [∀ v, LocallyCompactSpace (L v)]
  [∀ v, MeasurableSpace (L v)] [∀ v, BorelSpace (L v)]

/-- Integrate a terminal chart first in its original signed last coordinate, then in
Liu's last-entry coordinate. The slice measure is exactly the same source norm gauge at
the shifted norm value, and only the product Haar on the last coordinate changes. -/
theorem terminal_chart_disintegration (μX : Measure X) (μ : ∀ v, Measure (L v))
    [∀ v, (μ v).IsAddHaarMeasure] [∀ v, Regular (μ v)] [∀ v, SigmaFinite (μ v)]
    (a : X → Kˣ) (b : X → K) (normOfLast : (∀ v, L v) → K) (c : K)
    (π barπ : ∀ v, (L v)ˣ)
    (hbar : LiuTerminalModulus.md Finset.univ barπ = LiuTerminalModulus.md Finset.univ π)
    (F : (X × K) → (∀ v, L v) → ℂ)
    (hF : Measurable (fun w => ∫ z, F z w ∂splitFibreGauge μX a (fun x => b x + normOfLast w) c)) :
    let last (t : ∀ v, L v) (v : V) := ((-barπ⁻¹ : ∀ v, (L v)ˣ) v : L v) * t v
    (∫ w, (∫ z, F z w ∂splitFibreGauge μX a (fun x => b x + normOfLast w) c) ∂Measure.pi μ) =
      (LiuTerminalModulus.md Finset.univ π)⁻¹ •
        ∫ t, (∫ z, F z (last t) ∂splitFibreGauge μX a b (c - normOfLast (last t))) ∂Measure.pi μ := by
  have h := Liu.WeightedHaar.terminal_last_coordinate_integral μ π barπ hbar _ hF
  simpa only [splitFibreGauge_add_last] using h

#print axioms terminal_chart_disintegration

end Liu.FloorHaar
