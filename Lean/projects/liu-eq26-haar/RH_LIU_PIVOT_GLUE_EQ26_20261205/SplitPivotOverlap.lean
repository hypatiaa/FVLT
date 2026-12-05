import SplitWeightedHaar

/-! Compatibility of two solved split Hermitian pivots on their common domain.
The formula works on arbitrary measurable tests, including unbounded ones. -/

open Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace Liu.PivotGlue

variable {K : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private theorem haarChar_neg_one : distribHaarChar K (-1 : Kˣ) = 1 := by
  have he : distribHaarChar K (-1 : Kˣ) * distribHaarChar K (-1 : Kˣ) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  apply NNReal.eq
  let x : ℝ := distribHaarChar K (-1 : Kˣ)
  change x = 1
  have hh : x * x = 1 := by
    dsimp [x]
    simpa only [NNReal.coe_mul, NNReal.coe_one] using congrArg (fun t : ℝ≥0 => (t : ℝ)) he
  have hx : 0 ≤ x := NNReal.coe_nonneg _
  have hz : (x - 1) * (x + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h <;> linarith

/-- Interchanging the solved scalar in `a*u + b*v = c` preserves the full weighted
measure. The change between the free scalars has slope `-b/a`. -/
theorem lintegral_two_pivot_overlap (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ]
    (a b : Kˣ) (c : K) (F : K × K → ℝ≥0∞) (hF : Measurable F) :
    (distribHaarChar K a⁻¹ : ℝ≥0∞) * (∫⁻ v, F ((c - (b : K)*v)/(a : K), v) ∂μ) =
      (distribHaarChar K b⁻¹ : ℝ≥0∞) * (∫⁻ u, F (u, (c - (a : K)*u)/(b : K)) ∂μ) := by
  let k : Kˣ := -b * a⁻¹
  let f (v : K) := (k : K)*v + c/(a : K)
  let G (u : K) := F (u, (c - (a : K)*u)/(b : K))
  have hf (v : K) : f v = (c - (b : K)*v)/(a : K) := by
    dsimp [f, k]
    simp only [Units.val_inv_eq_inv_val, div_eq_mul_inv]
    ring
  have hs (v : K) : (c - (a : K)*f v)/(b : K) = v := by
    rw [hf]
    have ha := a.ne_zero
    have hb := b.ne_zero
    field_simp
    ring
  have hG : Measurable G := by unfold G; fun_prop
  have hfm : Measurable f := by unfold f; fun_prop
  have hprod : a⁻¹ * k⁻¹ = (-1 : Kˣ) * b⁻¹ := by
    apply Units.ext
    change (↑a⁻¹ : K) * (↑k⁻¹ : K) = (↑(-1 : Kˣ) : K) * (↑b⁻¹ : K)
    simp [k]
  have hfactor : (distribHaarChar K a⁻¹ : ℝ≥0∞) * (distribHaarChar K k⁻¹ : ℝ≥0∞) =
      (distribHaarChar K b⁻¹ : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, ← map_mul, hprod, map_mul, haarChar_neg_one, one_mul]
  calc
    _ = (distribHaarChar K a⁻¹ : ℝ≥0∞) * (∫⁻ v, G (f v) ∂μ) := by
      congr 1
      exact lintegral_congr fun v => by unfold G; rw [hs, hf]
    _ = (distribHaarChar K a⁻¹ : ℝ≥0∞) * (∫⁻ u, G u ∂Measure.map f μ) := by
      rw [lintegral_map hG hfm]
    _ = _ := by
      rw [show Measure.map f μ = distribHaarChar K k⁻¹ • μ from
        Liu.WeightedHaar.map_affine_haar μ k (c / (a : K)), lintegral_smul_measure]
      change (distribHaarChar K a⁻¹ : ℝ≥0∞) *
          ((distribHaarChar K k⁻¹ : ℝ≥0∞) * ∫⁻ u, G u ∂μ) = _
      rw [← mul_assoc, hfactor]

section Parameters

variable {X : Type*} [MeasurableSpace X] [SecondCountableTopology K]

/-- The measure on a common pivot domain, with `X` containing the other coordinates
and with both pivot coefficients units. The two solved coordinates retain their order. -/
noncomputable def twoPivotGauge (μX : Measure X) (μ : Measure K)
    (a b : X → Kˣ) (c : X → K) : Measure (X × (K × K)) :=
  Measure.map (fun p : X × K => (p.1, ((c p.1 - (b p.1 : K)*p.2)/(a p.1 : K), p.2)))
    ((μX.prod μ).withDensity fun p => (distribHaarChar K (a p.1)⁻¹ : ℝ≥0∞))

/-- The gauge solving for the other scalar, written in the same ambient coordinate order. -/
noncomputable def twoPivotGaugeOther (μX : Measure X) (μ : Measure K)
    (a b : X → Kˣ) (c : X → K) : Measure (X × (K × K)) :=
  Measure.map (fun p : X × K => (p.1, (p.2, (c p.1 - (a p.1 : K)*p.2)/(b p.1 : K))))
    ((μX.prod μ).withDensity fun p => (distribHaarChar K (b p.1)⁻¹ : ℝ≥0∞))

set_option linter.overlappingInstances false in
/-- Equality of the two chart measures on an overlap. The same parameter measure occurs
on the two sides, so the result also holds with the parameters restricted to a smaller box. -/
theorem twoPivotGauge_eq_other (μX : Measure X) (μ : Measure K) [μ.IsAddHaarMeasure]
    [Regular μ] [SFinite μ] (a b : X → Kˣ) (c : X → K)
    (ha : Measurable fun x => (a x : K)) (hb : Measurable fun x => (b x : K)) (hc : Measurable c)
    (hda : Measurable fun x => distribHaarChar K (a x)⁻¹)
    (hdb : Measurable fun x => distribHaarChar K (b x)⁻¹) :
    twoPivotGauge μX μ a b c = twoPivotGaugeOther μX μ a b c := by
  apply (Measure.ext_iff_lintegral _).2
  intro F hF
  let L (p : X × K) := (p.1, ((c p.1 - (b p.1 : K)*p.2)/(a p.1 : K), p.2))
  let R (p : X × K) := (p.1, (p.2, (c p.1 - (a p.1 : K)*p.2)/(b p.1 : K)))
  have hL : Measurable L := measurable_fst.prodMk
    (((hc.comp measurable_fst).sub ((hb.comp measurable_fst).mul measurable_snd)).div
      (ha.comp measurable_fst) |>.prodMk measurable_snd)
  have hR : Measurable R := measurable_fst.prodMk
    (measurable_snd.prodMk (((hc.comp measurable_fst).sub
      ((ha.comp measurable_fst).mul measurable_snd)).div (hb.comp measurable_fst)))
  let Ld (p : X × K) := (distribHaarChar K (a p.1)⁻¹ : ℝ≥0∞)
  let Rd (p : X × K) := (distribHaarChar K (b p.1)⁻¹ : ℝ≥0∞)
  have hLd : Measurable Ld := (hda.comp measurable_fst).coe_nnreal_ennreal
  have hRd : Measurable Rd := (hdb.comp measurable_fst).coe_nnreal_ennreal
  change (∫⁻ z, F z ∂Measure.map L ((μX.prod μ).withDensity Ld)) =
    ∫⁻ z, F z ∂Measure.map R ((μX.prod μ).withDensity Rd)
  rw [lintegral_map hF hL, lintegral_map hF hR]
  change (∫⁻ z, (F ∘ L) z ∂(μX.prod μ).withDensity Ld) =
    ∫⁻ z, (F ∘ R) z ∂(μX.prod μ).withDensity Rd
  rw [lintegral_withDensity_eq_lintegral_mul _ hLd (hF.comp hL),
    lintegral_withDensity_eq_lintegral_mul _ hRd (hF.comp hR)]
  rw [lintegral_prod _ (hLd.mul (hF.comp hL)).aemeasurable,
    lintegral_prod _ (hRd.mul (hF.comp hR)).aemeasurable]
  apply lintegral_congr
  intro x
  have hFx : Measurable (fun y : K × K => F (x,y)) := hF.comp (measurable_const.prodMk measurable_id)
  have hLx : Measurable (fun v : K => F (x, ((c x - (b x : K)*v)/(a x : K), v))) := by fun_prop
  have hRx : Measurable (fun u : K => F (x, (u, (c x - (a x : K)*u)/(b x : K)))) := by fun_prop
  change (∫⁻ v, (distribHaarChar K (a x)⁻¹ : ℝ≥0∞) * F (x, ((c x-(b x : K)*v)/(a x : K),v)) ∂μ) =
    ∫⁻ u, (distribHaarChar K (b x)⁻¹ : ℝ≥0∞) * F (x, (u,(c x-(a x : K)*u)/(b x : K))) ∂μ
  rw [lintegral_const_mul _ hLx, lintegral_const_mul _ hRx]
  exact lintegral_two_pivot_overlap μ (a x) (b x) (c x) _ hFx

end Parameters

#print axioms lintegral_two_pivot_overlap
#print axioms twoPivotGauge_eq_other

end Liu.PivotGlue
