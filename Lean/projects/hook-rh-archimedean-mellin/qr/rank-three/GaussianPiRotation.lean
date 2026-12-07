import GaussianRadius
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory MeasureTheory.Measure Set WithLp
open scoped ENNReal BigOperators

noncomputable section

namespace RelativeFock

private theorem measurable_product {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (f : ι → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x : ι → α ↦ ∏ i, f i (x i)) :=
  Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)

private theorem lintegral_pi_product_fin {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (n : ℕ) (f : Fin n → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin n ↦ μ)) =
      ∏ i, ∫⁻ t, f i t ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) ↦ μ))
        (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    let g (p : α × (Fin n → α)) := f 0 p.1 * ∏ i, f i.succ (p.2 i)
    have hg : Measurable g :=
      ((hf 0).comp measurable_fst).mul
        ((measurable_product (fun i : Fin n ↦ f i.succ) (fun i ↦ hf i.succ)).comp measurable_snd)
    have hpoint (x : Fin (n + 1) → α) : (∏ i, f i (x i)) = g (e x) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hpoint]
    rw [he.lintegral_comp hg, Fin.prod_univ_succ]
    change (∫⁻ p, f 0 p.1 * (∏ i, f i.succ (p.2 i))
      ∂μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) = _
    rw [lintegral_prod_mul (hf 0).aemeasurable
      (measurable_product (fun i : Fin n ↦ f i.succ) (fun i ↦ hf i.succ)).aemeasurable,
      ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]

private theorem lintegral_pi_product {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : ι → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : ι ↦ μ)) =
      ∏ i, ∫⁻ t, f i t ∂μ := by
  classical
  let e := (Fintype.equivFin ι).symm
  have he := measurePreserving_piCongrLeft (α := fun _ : ι ↦ α) (fun _ ↦ μ) e
  rw [← he.lintegral_comp (measurable_product f hf)]
  have hpoint (x : Fin (Fintype.card ι) → α) :
      (∏ i, f i (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) e x i)) =
        ∏ j, f (e j) (x j) := by
    rw [← e.prod_comp (fun i ↦ f i (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) e x i))]
    apply Finset.prod_congr rfl
    intro j _
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  simp_rw [hpoint]
  rw [lintegral_pi_product_fin μ _ (fun j ↦ f (e j)) (fun j ↦ hf (e j))]
  exact e.prod_comp (fun i ↦ ∫⁻ t, f i t ∂μ)

private def density (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (complexGaussianDensity z)

private theorem density_measurable : Measurable density := by
  unfold density complexGaussianDensity
  fun_prop

private def piDensity {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ≥0∞ :=
  ∏ i, density (x i)

private theorem gaussianPi_eq_density {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι ↦ complexGaussian) =
      (volume : Measure (ι → ℂ)).withDensity piDensity := by
  classical
  have : IsProbabilityMeasure complexGaussian := complexGaussian_probability
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi (Set.to_countable _) fun i _ ↦ hs i)]
  rw [← lintegral_indicator (MeasurableSet.pi (Set.to_countable _) fun i _ ↦ hs i)]
  have hfactor (x : ι → ℂ) :
      (Set.pi univ s).indicator piDensity x = ∏ i, (s i).indicator density (x i) := by
    by_cases hx : ∀ i, x i ∈ s i
    · rw [indicator_of_mem (mem_univ_pi.mpr hx)]
      simp only [piDensity, indicator_of_mem (hx _)]
    · obtain ⟨i, hi⟩ := not_forall.mp hx
      rw [indicator_of_notMem (fun h ↦ hx (mem_univ_pi.mp h))]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  simp_rw [hfactor]
  rw [volume_pi, lintegral_pi_product _ _ (fun i ↦ density_measurable.indicator (hs i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [lintegral_indicator (hs i), complexGaussian, withDensity_apply _ (hs i)]
  rfl

private theorem piDensity_eq_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    piDensity (ofLp x) =
      ENNReal.ofReal (Real.pi⁻¹ ^ Fintype.card ι * Real.exp (-‖x‖ ^ 2)) := by
  unfold piDensity density complexGaussianDensity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum, Finset.sum_neg_distrib,
    PiLp.norm_sq_eq_of_L2]

private theorem preserves_density {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (d : E → ℝ≥0∞) (hd : Measurable d) {T : E → E} (hT : MeasurePreserving T μ μ)
    (hinv : ∀ x, d (T x) = d x) :
    MeasurePreserving T (μ.withDensity d) (μ.withDensity d) := by
  refine ⟨hT.measurable, Measure.ext_of_lintegral _ fun F hF ↦ ?_⟩
  have hcomp : Measurable (fun x ↦ F (T x)) := hF.comp hT.measurable
  rw [lintegral_map hF hT.measurable, lintegral_withDensity_eq_lintegral_mul μ hd hcomp,
    lintegral_withDensity_eq_lintegral_mul μ hd hF]
  have h := (lintegral_map (μ := μ) (hd.mul hF) hT.measurable).symm
  rw [hT.map_eq] at h
  simpa only [Pi.mul_apply, hinv] using h

private theorem volumePi_isometry_preserving {ι : Type*} [Fintype ι]
    (e : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    MeasurePreserving (fun x : ι → ℂ ↦ ofLp (e (toLp 2 x))) := by
  let j := MeasurableEquiv.toLp 2 (ι → ℂ)
  let m := (volume : Measure (ι → ℂ)).map j
  let eR : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
    { toLinearEquiv := e.toLinearEquiv.restrictScalars ℝ, norm_map' := e.norm_map }
  have hm : IsAddHaarMeasure m :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ ℂ)).symm).isAddHaarMeasure_map volume
  have hHaar := isAddLeftInvariant_eq_smul m volume
  have he : MeasurePreserving eR m m := by
    refine ⟨eR.continuous.measurable, ?_⟩
    conv_lhs => rw [hHaar]
    rw [Measure.map_smul _ eR.continuous.measurable.aemeasurable,
      eR.measurePreserving.map_eq, ← hHaar]
  have hj : MeasurePreserving j volume m := ⟨j.measurable, rfl⟩
  exact (MeasurePreserving.symm j hj).comp (he.comp hj)

/-- Complex-linear isometries of Euclidean space preserve the finite product of the
actual scalar complex Gaussian in its raw coordinates. -/
theorem gaussianPi_isometry_preserving {ι : Type*} [Fintype ι]
    (e : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    MeasurePreserving (fun x : ι → ℂ ↦ ofLp (e (toLp 2 x)))
      (Measure.pi (fun _ : ι ↦ complexGaussian)) (Measure.pi (fun _ : ι ↦ complexGaussian)) := by
  rw [gaussianPi_eq_density]
  apply preserves_density _ _ (measurable_product (fun _ ↦ density) (fun _ ↦ density_measurable))
    (volumePi_isometry_preserving e)
  intro p
  change piDensity (ofLp (e (toLp 2 p))) = piDensity p
  rw [piDensity_eq_norm, e.norm_map]
  exact (piDensity_eq_norm (toLp 2 p)).symm

/-- Every fixed unitary matrix preserves the actual finite product of complex Gaussian laws. -/
theorem gaussianPi_unitary_preserving {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    MeasurePreserving (Matrix.mulVec (U : Matrix ι ι ℂ))
      (Measure.pi (fun _ : ι ↦ complexGaussian)) (Measure.pi (fun _ : ι ↦ complexGaussian)) := by
  let φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
  let u := Unitary.map
    { toFun := φ, map_one' := map_one φ, map_mul' := map_mul φ, map_star' := map_star φ } U
  exact gaussianPi_isometry_preserving (Unitary.linearIsometryEquiv u)

end RelativeFock
