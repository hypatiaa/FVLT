import ArchimedeanGammaMoments

/-!
The remaining probabilistic input is an unweighted product law for positive QR.
The angular weight and the staircase diagonal powers are separate inputs.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace RelativeFock

variable {f q : ℕ}

def bartlettShape (i : Fin q × Fin f) : ℝ := (i.1.val : ℝ) + 1

def bartlettLaw (f q : ℕ) : Measure (RadiusConfig f q) :=
  Measure.pi fun i ↦ gammaMeasure (bartlettShape i) 1

def diagonalWeight (B Δ : ℕ) (i : Fin q × Fin f) : ℝ :=
  (B : ℝ) + ((Δ : ℝ) - 1) * i.1.val

private theorem bartlettShape_pos (i : Fin q × Fin f) : 0 < bartlettShape i := by
  unfold bartlettShape
  positivity

private instance bartlettLaw_probability : IsProbabilityMeasure (bartlettLaw f q) := by
  let (i : Fin q × Fin f) : IsProbabilityMeasure (gammaMeasure (bartlettShape i) 1) :=
    isProbabilityMeasure_gammaMeasure (bartlettShape_pos i) zero_lt_one
  unfold bartlettLaw
  infer_instance

private theorem shifted_diagonal_shape (B Δ : ℕ) (i : Fin q × Fin f) :
    bartlettShape i + diagonalWeight B Δ i = (B : ℝ) + 1 + (Δ : ℝ) * i.1.val := by
  unfold bartlettShape diagonalWeight
  ring

private theorem bartlett_rpow_product (s : Fin q × Fin f → ℝ)
    (hs : ∀ i, 0 < bartlettShape i + s i) :
    Integrable (fun r : RadiusConfig f q ↦ ∏ i, r i ^ s i) (bartlettLaw f q) ∧
      (∫ r : RadiusConfig f q, ∏ i, r i ^ s i ∂bartlettLaw f q) =
        ∏ i, Real.Gamma (bartlettShape i + s i) / Real.Gamma (bartlettShape i) := by
  let (i : Fin q × Fin f) : IsProbabilityMeasure (gammaMeasure (bartlettShape i) 1) :=
    isProbabilityMeasure_gammaMeasure (bartlettShape_pos i) zero_lt_one
  have h (i : Fin q × Fin f) := gammaMeasure_rpow_moment (bartlettShape_pos i) (hs i)
  unfold bartlettLaw
  refine ⟨Integrable.fintype_prod (fun i ↦ (h i).1), ?_⟩
  rw [integral_fintype_prod_eq_prod (μ := fun i ↦ gammaMeasure (bartlettShape i) 1)
    (fun i (x : ℝ) ↦ x ^ s i)]
  exact Finset.prod_congr rfl (fun i _ ↦ (h i).2)

/-- Exact moments on the actual Gaussian input space, conditional on the unweighted
joint law of the angular coordinates and squared QR diagonals. -/
theorem archimedeanMellinBridge_of_bartlett
    (B Δ : ℕ) (μ : Measure (FockConfig f q)) (P : FockConfig f q → ℂ)
    (logRadius : FockConfig f q → Fin q → Fin f → ℝ) {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [SFinite ν] (angle : FockConfig f q → A) (W : A → ℝ)
    (ha : Measurable angle) (hr : Measurable (expRadius logRadius))
    (hW : Measurable W) (hWI : Integrable W ν)
    (hWpos : 0 < ∫ a, W a ∂ν)
    (hBartlett : Measure.map (fun Z ↦ (angle Z, expRadius logRadius Z)) μ =
      ν.prod (bartlettLaw f q))
    (hFactor : ∀ᵐ Z ∂μ, ‖P Z‖ ^ 2 =
      W (angle Z) * ∏ i, (expRadius logRadius Z i) ^ diagonalWeight B Δ i) :
    ArchimedeanMellinBridge B Δ μ P logRadius := by
  let d := diagonalWeight (f := f) (q := q) B Δ
  let τ : (ℕ → Fin f → ℝ) → Fin q × Fin f → ℝ :=
    fun η i ↦ center (η i.1.val) i.2
  have hcoords : Measurable (fun Z ↦ (angle Z, expRadius logRadius Z)) := ha.prodMk hr
  have raw (s : Fin q × Fin f → ℝ) (hs : ∀ i, 0 < bartlettShape i + s i) :
      Integrable (fun Z ↦ W (angle Z) * ∏ i, expRadius logRadius Z i ^ s i) μ ∧
        (∫ Z, W (angle Z) * ∏ i, expRadius logRadius Z i ^ s i ∂μ) =
          (∫ a, W a ∂ν) *
            ∏ i, Real.Gamma (bartlettShape i + s i) / Real.Gamma (bartlettShape i) := by
    obtain ⟨hI, hM⟩ := bartlett_rpow_product s hs
    let G : A × RadiusConfig f q → ℝ := fun p ↦ W p.1 * ∏ i, p.2 i ^ s i
    have hG : Measurable G := by unfold G; fun_prop
    have hGI : Integrable G (Measure.map (fun Z ↦ (angle Z, expRadius logRadius Z)) μ) := by
      rw [hBartlett]
      exact hWI.mul_prod hI
    refine ⟨hGI.comp_measurable hcoords, ?_⟩
    change (∫ Z, G (angle Z, expRadius logRadius Z) ∂μ) = _
    rw [← integral_map hcoords.aemeasurable hG.aestronglyMeasurable, hBartlett]
    exact (integral_prod_mul W (fun r : RadiusConfig f q ↦ ∏ i, r i ^ s i)).trans
      (congrArg ((∫ a, W a ∂ν) * ·) hM)
  have hdpos (i : Fin q × Fin f) : 0 < bartlettShape i + d i := by
    rw [shifted_diagonal_shape]
    positivity
  have hbase : (∫ Z, ‖P Z‖ ^ 2 ∂μ) = (∫ a, W a ∂ν) *
      ∏ i, Real.Gamma (bartlettShape i + d i) / Real.Gamma (bartlettShape i) :=
    (integral_congr_ae hFactor).trans (raw d hdpos).2
  refine ⟨?_, fun η hη ↦ ?_⟩
  · rw [hbase]
    exact mul_pos hWpos (Finset.prod_pos fun i _ ↦
      div_pos (Real.Gamma_pos_of_pos (hdpos i)) (Real.Gamma_pos_of_pos (bartlettShape_pos i)))
  · have hs (i : Fin q × Fin f) : 0 < bartlettShape i + (d i + τ η i) := by
      rw [← add_assoc, shifted_diagonal_shape]
      exact hη i.1 i.2
    have hinsert : (fun Z ↦ ‖P Z‖ ^ 2 * relativeInsertion (logRadius Z) η)
        =ᵐ[μ] fun Z ↦ W (angle Z) * ∏ i, expRadius logRadius Z i ^ (d i + τ η i) := by
      filter_upwards [hFactor] with Z hZ
      rw [hZ, ← radiusMellin_expRadius logRadius η Z]
      unfold radiusMellin
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl (fun i _ ↦
        (Real.rpow_add (Real.exp_pos _) (d i) (τ η i)).symm)
    obtain ⟨hI, hM⟩ := raw (fun i ↦ d i + τ η i) hs
    refine ⟨hI.congr hinsert.symm, ?_⟩
    unfold fockRelativeMoment
    rw [integral_congr_ae hinsert, hM, hbase, mul_div_mul_left _ _ hWpos.ne', ← Finset.prod_div_distrib]
    calc
      _ = ∏ i : Fin q × Fin f,
          Real.Gamma ((B : ℝ) + 1 + (Δ : ℝ) * i.1.val + τ η i) /
            Real.Gamma ((B : ℝ) + 1 + (Δ : ℝ) * i.1.val) := by
          refine Finset.prod_congr rfl (fun i _ ↦ ?_)
          rw [← add_assoc, shifted_diagonal_shape]
          exact div_div_div_cancel_right₀ (Real.Gamma_pos_of_pos (bartlettShape_pos i)).ne' _ _
      _ = towerMellin (B : ℝ) (Δ : ℝ) q η := by
          rw [← Finset.univ_product_univ, Finset.prod_product]
          unfold towerMellin relativeMellin
          rw [← Fin.prod_univ_eq_prod_range]

end RelativeFock

#print axioms RelativeFock.archimedeanMellinBridge_of_bartlett
