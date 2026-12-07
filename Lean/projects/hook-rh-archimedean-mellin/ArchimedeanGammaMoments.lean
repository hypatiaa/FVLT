import RelativeFockBridge
import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Pi

/-!
The Euler Gamma and finite product portions of the Hook-RH Mellin bridge.
The weighted QR pushforward remains an explicit input.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

noncomputable section

namespace RelativeFock

private theorem gammaDensity_mul_rpow_ae {a t : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ (gammaPDF a 1 x).toReal • x ^ t)
      =ᵐ[volume] (Ioi (0 : ℝ)).indicator
        (fun x ↦ (Real.Gamma a)⁻¹ * (Real.exp (-x) * x ^ (a + t - 1))) := by
  have hzero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hzero] with x hx
  rcases lt_or_gt_of_ne hx with hn | hp
  · simp [gammaPDF_of_neg hn, not_lt.mpr hn.le]
  · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hp),
      gammaPDF_of_nonneg hp.le, ENNReal.toReal_ofReal]
    · simp only [smul_eq_mul, one_mul, Real.one_rpow, one_div]
      rw [show a + t - 1 = (a - 1) + t by ring, Real.rpow_add hp]
      ring
    · positivity

/-- The real Mellin moment and convergence domain of Mathlib's rate-one Gamma law. -/
theorem gammaMeasure_rpow_moment {a t : ℝ} (ha : 0 < a) (ht : 0 < a + t) :
    Integrable (fun x : ℝ ↦ x ^ t) (gammaMeasure a 1) ∧
      (∫ x : ℝ, x ^ t ∂gammaMeasure a 1) = Real.Gamma (a + t) / Real.Gamma a := by
  have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal a 1).ennreal_ofReal
  have hf : ∀ᵐ x : ℝ ∂volume, gammaPDF a 1 x < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hkernel := gammaDensity_mul_rpow_ae (t := t) ha
  constructor
  · rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' hm hf]
    apply Integrable.congr _ hkernel.symm
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (Real.GammaIntegral_convergent ht).const_mul _
  · rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm hf,
      integral_congr_ae hkernel, integral_indicator measurableSet_Ioi, integral_const_mul,
      ← Real.Gamma_eq_integral ht]
    ring

abbrev RadiusConfig (f q : ℕ) := Fin q × Fin f → ℝ

def gammaTowerLaw (B Δ : ℕ) (f q : ℕ) : Measure (RadiusConfig f q) :=
  Measure.pi fun i ↦ gammaMeasure ((B : ℝ) + 1 + (Δ : ℝ) * i.1.val) 1

variable {f q : ℕ}

def radiusMellin (η : ℕ → Fin f → ℝ) (r : RadiusConfig f q) : ℝ :=
  ∏ i, r i ^ center (η i.1.val) i.2

theorem radiusMellin_measurable (η : ℕ → Fin f → ℝ) :
    Measurable (radiusMellin (q := q) η) := by
  unfold radiusMellin
  fun_prop

/-- Fubini for the full tower, with the formula unfolded to Hook-RH's notation. -/
theorem gammaTower_moment (B Δ : ℕ) (η : ℕ → Fin f → ℝ)
    (hη : ∀ u : Fin q, ∀ v : Fin f,
      0 < (B : ℝ) + 1 + (Δ : ℝ) * u.val + center (η u.val) v) :
    Integrable (radiusMellin η) (gammaTowerLaw B Δ f q) ∧
      (∫ r, radiusMellin η r ∂gammaTowerLaw B Δ f q) =
        towerMellin (B : ℝ) (Δ : ℝ) q η := by
  let a : Fin q × Fin f → ℝ := fun i ↦ (B : ℝ) + 1 + (Δ : ℝ) * i.1.val
  have ha (i : Fin q × Fin f) : 0 < a i := by dsimp [a]; positivity
  let (i : Fin q × Fin f) : IsProbabilityMeasure (gammaMeasure (a i) 1) :=
    isProbabilityMeasure_gammaMeasure (ha i) zero_lt_one
  have h (i : Fin q × Fin f) := gammaMeasure_rpow_moment (ha i) (hη i.1 i.2)
  change Integrable (radiusMellin η) (Measure.pi fun i ↦ gammaMeasure (a i) 1) ∧ _
  refine ⟨Integrable.fintype_prod (fun i ↦ (h i).1), ?_⟩
  change (∫ r : RadiusConfig f q, ∏ i, r i ^ center (η i.1.val) i.2
      ∂(Measure.pi fun i ↦ gammaMeasure (a i) 1)) = _
  rw [integral_fintype_prod_eq_prod (μ := fun i ↦ gammaMeasure (a i) 1)
    (fun i (x : ℝ) ↦ x ^ center (η i.1.val) i.2)]
  simp_rw [(h _).2]
  rw [← Finset.univ_product_univ, Finset.prod_product]
  unfold towerMellin relativeMellin
  rw [← Fin.prod_univ_eq_prod_range]

def expRadius (logRadius : FockConfig f q → Fin q → Fin f → ℝ)
    (Z : FockConfig f q) : RadiusConfig f q :=
  fun i ↦ Real.exp (logRadius Z i.1 i.2)

theorem radiusMellin_expRadius (logRadius : FockConfig f q → Fin q → Fin f → ℝ)
    (η : ℕ → Fin f → ℝ) (Z : FockConfig f q) :
    radiusMellin η (expRadius logRadius Z) = relativeInsertion (logRadius Z) η := by
  simp only [radiusMellin, expRadius, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, ← Real.exp_sum, relativeInsertion]
  congr 1
  rw [← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _))

def normWeighted (μ : Measure (FockConfig f q)) (P : FockConfig f q → ℂ) :
    Measure (FockConfig f q) :=
  μ.withDensity fun Z ↦ ENNReal.ofReal (‖P Z‖ ^ 2)

/-- The weighted radial law suffices to construct the exact upstream bridge.
The same polynomial and same exponential radius map occur in the premise and conclusion. -/
theorem archimedeanMellinBridge_of_weighted_qr_law (B Δ : ℕ)
    (μ : Measure (FockConfig f q)) (P : FockConfig f q → ℂ)
    (logRadius : FockConfig f q → Fin q → Fin f → ℝ)
    (hP : Measurable P) (hr : Measurable (expRadius logRadius))
    (hZ : 0 < ∫ Z, ‖P Z‖ ^ 2 ∂μ)
    (hQR : Measure.map (expRadius logRadius) (normWeighted μ P) =
      ENNReal.ofReal (∫ Z, ‖P Z‖ ^ 2 ∂μ) • gammaTowerLaw B Δ f q) :
    ArchimedeanMellinBridge B Δ μ P logRadius := by
  refine ⟨hZ, fun η hη ↦ ?_⟩
  obtain ⟨hI, hM⟩ := gammaTower_moment B Δ η hη
  have hd : Measurable (fun Z ↦ ENNReal.ofReal (‖P Z‖ ^ 2)) := by fun_prop
  have hfin : ∀ᵐ Z ∂μ, ENNReal.ofReal (‖P Z‖ ^ 2) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hcomp (Z : FockConfig f q) :
      (radiusMellin η ∘ expRadius logRadius) Z = relativeInsertion (logRadius Z) η :=
    radiusMellin_expRadius logRadius η Z
  have hnorm (Z : FockConfig f q) :
      (ENNReal.ofReal (‖P Z‖ ^ 2)).toReal = ‖P Z‖ ^ 2 :=
    ENNReal.toReal_ofReal (sq_nonneg _)
  constructor
  · have hmap : Integrable (radiusMellin η)
        (Measure.map (expRadius logRadius) (normWeighted μ P)) := by
      rw [hQR]
      exact hI.smul_measure ENNReal.ofReal_ne_top
    have hweighted := hmap.comp_measurable hr
    rw [normWeighted, integrable_withDensity_iff_integrable_smul' hd hfin] at hweighted
    simpa only [hcomp, hnorm, smul_eq_mul] using hweighted
  · have H := integral_map (μ := normWeighted μ P) hr.aemeasurable
      (f := radiusMellin η) (radiusMellin_measurable η).aestronglyMeasurable
    rw [hQR, integral_smul_measure, ENNReal.toReal_ofReal hZ.le, hM, normWeighted,
      integral_withDensity_eq_integral_toReal_smul hd hfin] at H
    simp only [← Function.comp_apply (f := radiusMellin η) (g := expRadius logRadius),
      hcomp, hnorm, smul_eq_mul] at H
    unfold fockRelativeMoment
    rw [← H]
    field_simp

end RelativeFock

#print axioms RelativeFock.gammaMeasure_rpow_moment
#print axioms RelativeFock.gammaTower_moment
#print axioms RelativeFock.radiusMellin_expRadius
#print axioms RelativeFock.archimedeanMellinBridge_of_weighted_qr_law
