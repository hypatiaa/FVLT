import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TerminalProductHaar

/-! The determinant formula for finite products of scalar additive Haar measures
over a locally compact normed field. The transvection proof adapts Mathlib's
Fubini proof for real Lebesgue measure to an explicit scalar Haar measure. -/

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Liu.FloorHaar

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]
  [NontriviallyNormedField K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableAdd₂ K]

private theorem measurable_matrix_toLin (M : Matrix ι ι K) : Measurable (toLin' M) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun x : ι → K => ∑ j, M i j * x j)
  exact Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).const_mul _)

/-- An elementary transvection preserves product additive Haar. The changing
coordinate is a translation with the other coordinates held fixed. -/
theorem measurePreserving_transvection_product_haar
    (μ : Measure K) [μ.IsAddHaarMeasure] [SigmaFinite μ] (t : TransvectionStruct ι K) :
    MeasurePreserving (toLin' t.toMatrix)
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  have ht := measurable_matrix_toLin t.toMatrix
  refine ⟨ht, (pi_eq fun s hs => ?_).symm⟩
  have h2s : MeasurableSet (univ.pi s) := .pi countable_univ fun i _ => hs i
  simp_rw [← pi_pi, ← lintegral_indicator_one h2s]
  rw [lintegral_map (measurable_one.indicator h2s) ht]
  refine lintegral_eq_of_lmarginal_eq (μ := fun _ : ι => μ) {t.i}
    ((measurable_one.indicator h2s).comp ht) (measurable_one.indicator h2s) ?_
  simp_rw [lmarginal_singleton]
  ext x
  cases t with
  | mk i j hij c =>
    simp [transvection, single_mulVec, hij.symm, ← Function.update_add,
      lintegral_add_right_eq_self (μ := μ)
        (fun xi => indicator (univ.pi s) 1 (Function.update x i xi))]

variable [LocallyCompactSpace K]

/-- Invertible matrices rescale product additive Haar by the character of their
inverse determinant. This works over nonarchimedean local fields. -/
theorem map_matrix_product_haar_eq_smul
    (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (M : Matrix ι ι K) (hM : M.det ≠ 0) :
    Measure.map (toLin' M) (Measure.pi fun _ : ι => μ) =
      (distribHaarChar K (Units.mk0 M.det hM)⁻¹ : ℝ≥0∞) • Measure.pi fun _ : ι => μ := by
  suffices h : ∀ h : M.det ≠ 0,
      Measure.map (toLin' M) (Measure.pi fun _ : ι => μ) =
        (distribHaarChar K (Units.mk0 M.det h)⁻¹ : ℝ≥0∞) • Measure.pi fun _ : ι => μ by
    exact h hM
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD h
    have hentries (i : ι) : D i ≠ 0 := by
      rw [det_diagonal] at hD
      exact Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)
    let a (i : ι) := Units.mk0 (D i) (hentries i)
    have ha : (∏ i, a i) = Units.mk0 (det (diagonal D)) h := by
      apply Units.ext
      simp [a, det_diagonal]
    have hdiag : (toLin' (diagonal D) : (ι → K) → ι → K) =
        fun x i => (a i : K) * x i := by
      funext x i
      simp [a, diagonal_toLin']
    rw [hdiag, Liu.WeightedHaar.map_product_scalar_haar (fun _ : ι => μ) a, ← ha]
    rw [← Finset.prod_inv_distrib, map_prod, ENNReal.ofNNReal_finsetProd]
  · intro t h
    have hunit : Units.mk0 t.toMatrix.det h = 1 := Units.ext (by simp)
    rw [hunit, inv_one, map_one, ENNReal.coe_one, one_smul]
    exact (measurePreserving_transvection_product_haar μ t).map_eq
  · intro A B hA hB hmapA hmapB hAB
    have hunit : Units.mk0 (A * B).det hAB =
        Units.mk0 A.det hA * Units.mk0 B.det hB := Units.ext (det_mul A B)
    have hmA := measurable_matrix_toLin A
    have hmB := measurable_matrix_toLin B
    rw [toLin'_mul, LinearMap.coe_comp, ← Measure.map_map hmA hmB, hmapB hB,
      Measure.map_smul _ hmA.aemeasurable, hmapA hA, smul_smul, hunit, _root_.mul_inv_rev, map_mul,
      ENNReal.coe_mul]

/-- A determinant-one ambient linear map preserves the actual product additive
Haar measure, including at nonarchimedean places. -/
theorem measurePreserving_det_one_product_haar
    (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (M : Matrix ι ι K) (hM : M.det = 1) :
    MeasurePreserving (toLin' M) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  refine ⟨measurable_matrix_toLin M, ?_⟩
  have hdet : M.det ≠ 0 := by simp [hM]
  have hunit : Units.mk0 M.det hdet = 1 := Units.ext hM
  rw [map_matrix_product_haar_eq_smul μ M hdet, hunit, inv_one, map_one,
    ENNReal.coe_one, one_smul]

#print axioms measurePreserving_transvection_product_haar
#print axioms map_matrix_product_haar_eq_smul
#print axioms measurePreserving_det_one_product_haar

end Liu.FloorHaar
