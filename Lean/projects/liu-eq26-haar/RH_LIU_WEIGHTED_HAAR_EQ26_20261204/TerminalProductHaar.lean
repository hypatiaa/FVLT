import SplitWeightedHaar
import TerminalModulus

/-! The last-coordinate scaling for the actual product of local additive Haar measures. -/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace Liu.WeightedHaar

variable {V : Type*} [Fintype V] {K : V → Type*}
  [∀ v, NontriviallyNormedField (K v)] [∀ v, LocallyCompactSpace (K v)]
  [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]

/-- Coordinatewise scaling transports the semilocal product Haar with the product
of the inverse local additive moduli. -/
theorem map_product_scalar_haar (μ : ∀ v, Measure (K v)) [∀ v, (μ v).IsAddHaarMeasure]
    [∀ v, Regular (μ v)] [∀ v, SigmaFinite (μ v)] (a : ∀ v, (K v)ˣ) :
    Measure.map (fun t : (∀ v, K v) => fun v => (a v : K v) * t v) (Measure.pi μ) =
      (∏ v, (distribHaarChar (K v) (a v)⁻¹ : ℝ≥0∞)) • Measure.pi μ := by
  have hm (v : V) : Measurable (fun x : K v => (a v : K v) * x) := measurable_id.const_mul _
  have hlocal (v : V) : (μ v).map (fun x => (a v : K v) * x) =
      distribHaarChar (K v) (a v)⁻¹ • μ v := by
    simpa only [add_zero] using map_affine_haar (μ v) (a v) 0
  have hs (v : V) : SigmaFinite ((μ v).map (fun x => (a v : K v) * x)) := by
    rw [hlocal]
    infer_instance
  rw [Measure.pi_map_pi (fun v => (hm v).aemeasurable)]
  simp_rw [hlocal]
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, nnreal_smul_coe_apply,
    Finset.prod_mul_distrib]

/-- For `w = -barπ⁻¹ t`, the full additive Haar integral has Jacobian
`md(π)⁻¹`. This statement uses the actual product measure on the last coordinate. -/
theorem terminal_last_coordinate_integral (μ : ∀ v, Measure (K v))
    [∀ v, (μ v).IsAddHaarMeasure] [∀ v, Regular (μ v)] [∀ v, SigmaFinite (μ v)]
    (π barπ : ∀ v, (K v)ˣ)
    (hbar : LiuTerminalModulus.md Finset.univ barπ = LiuTerminalModulus.md Finset.univ π)
    (F : (∀ v, K v) → ℂ) (hF : Measurable F) :
    (∫ w, F w ∂Measure.pi μ) = (LiuTerminalModulus.md Finset.univ π)⁻¹ •
      ∫ t, F (fun v => ((-barπ⁻¹ : ∀ v, (K v)ˣ) v : K v) * t v) ∂Measure.pi μ := by
  let a := (-barπ⁻¹ : ∀ v, (K v)ˣ)
  let g (t : ∀ v, K v) := fun v => (a v : K v) * t v
  change (∫ w, F w ∂Measure.pi μ) = _ • ∫ t, F (g t) ∂Measure.pi μ
  have hg : Measurable g := Measurable.of_eval (fun v => (measurable_pi_apply v).const_mul _)
  have hfactor : (∏ v, (distribHaarChar (K v) (a v)⁻¹ : ℝ≥0∞)).toReal =
      LiuTerminalModulus.md Finset.univ π := by
    rw [ENNReal.toReal_prod]
    change LiuTerminalModulus.md Finset.univ a⁻¹ = _
    rw [LiuTerminalModulus.md_inv, LiuTerminalModulus.md_last_coordinate _ _ _ hbar, inv_inv]
  rw [← integral_map hg.aemeasurable hF.aestronglyMeasurable,
    show Measure.map g (Measure.pi μ) =
      (∏ v, (distribHaarChar (K v) (a v)⁻¹ : ℝ≥0∞)) • Measure.pi μ from map_product_scalar_haar μ a,
    integral_smul_measure, hfactor, smul_smul,
    inv_mul_cancel₀ (LiuTerminalModulus.md_pos Finset.univ π).ne', one_smul]

#print axioms map_product_scalar_haar
#print axioms terminal_last_coordinate_integral

end Liu.WeightedHaar
