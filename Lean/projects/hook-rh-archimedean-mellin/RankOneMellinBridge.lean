import ScalarGaussianQR

/-! The actual one-column Gaussian Fock bridge at any finite set of places. -/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace RelativeFock

variable {f : ℕ}

def rankOneConfig (z : Fin f → ℂ) : FockConfig f 1 :=
  fun v _ _ ↦ z v

def rankOneGaussian (f : ℕ) : Measure (FockConfig f 1) :=
  Measure.map rankOneConfig (Measure.pi fun _ ↦ complexGaussian)

def rankOnePolynomial (B : ℕ) (Z : FockConfig f 1) : ℂ :=
  ∏ v, Z v 0 0 ^ B

def rankOneLogRadius (Z : FockConfig f 1) : Fin 1 → Fin f → ℝ :=
  fun _ v ↦ Real.log (‖Z v 0 0‖ ^ 2)

private theorem rankOneConfig_measurable : Measurable (@rankOneConfig f) := by
  unfold rankOneConfig
  fun_prop

private theorem scalarLogMoment (B : ℕ) (t : ℝ) (ht : 0 < (B : ℝ) + 1 + t) :
    Integrable (fun z : ℂ ↦ ‖z ^ B‖ ^ 2 * Real.exp (t * Real.log (‖z‖ ^ 2)))
        complexGaussian ∧
      (∫ z : ℂ, ‖z ^ B‖ ^ 2 * Real.exp (t * Real.log (‖z‖ ^ 2)) ∂complexGaussian) =
        Real.Gamma ((B : ℝ) + 1 + t) := by
  have hzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  have hgauss : complexGaussian ≪ (volume : Measure ℂ) := withDensity_absolutelyContinuous _ _
  have heq : (fun z : ℂ ↦ ‖z ^ B‖ ^ 2 * Real.exp (t * Real.log (‖z‖ ^ 2)))
      =ᵐ[complexGaussian] scalarQRMoment B t := by
    filter_upwards [hgauss.ae_le hzero] with z hz
    have hn := norm_pos_iff.mpr hz
    rw [scalarQRMoment, Real.rpow_def_of_pos (sq_pos_of_pos hn), mul_comm t]
  obtain ⟨hi, hm⟩ := scalarGaussian_weighted_qr_moment B t ht
  exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans hm⟩

private theorem complexGaussian_prob : IsProbabilityMeasure complexGaussian := by
  have h := (scalarGaussian_weighted_qr_moment 0 0 (by norm_num)).2
  simp only [scalarQRMoment, pow_zero, norm_one, one_pow, Real.rpow_zero,
    mul_one, Nat.cast_zero, zero_add, add_zero, Real.Gamma_one, integral_const,
    smul_eq_mul] at h
  rw [isProbabilityMeasure_iff_real]
  exact h

private theorem rankOneRawMoment (B : ℕ) (t : Fin f → ℝ)
    (ht : ∀ v, 0 < (B : ℝ) + 1 + t v) :
    let g := fun Z : FockConfig f 1 ↦ ‖rankOnePolynomial B Z‖ ^ 2 *
      Real.exp (∑ v, t v * rankOneLogRadius Z 0 v)
    Integrable g (rankOneGaussian f) ∧
      (∫ Z, g Z ∂rankOneGaussian f) = ∏ v, Real.Gamma ((B : ℝ) + 1 + t v) := by
  let := complexGaussian_prob
  let g : Fin f → ℂ → ℝ := fun v z ↦ ‖z ^ B‖ ^ 2 * Real.exp (t v * Real.log (‖z‖ ^ 2))
  let G : FockConfig f 1 → ℝ := fun Z ↦ ‖rankOnePolynomial B Z‖ ^ 2 *
    Real.exp (∑ v, t v * rankOneLogRadius Z 0 v)
  let μ : Measure (Fin f → ℂ) := Measure.pi fun _ ↦ complexGaussian
  have hm : Measurable G := by
    unfold G rankOnePolynomial rankOneLogRadius
    fun_prop
  have heq (z : Fin f → ℂ) : G (rankOneConfig z) = ∏ v, g v (z v) := by
    simp only [G, g, rankOnePolynomial, rankOneConfig, rankOneLogRadius, norm_prod,
      ← Finset.prod_pow, Real.exp_sum, Finset.prod_mul_distrib]
  change Integrable G (Measure.map rankOneConfig μ) ∧
    (∫ Z, G Z ∂(Measure.map rankOneConfig μ)) = _
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hm.aestronglyMeasurable rankOneConfig_measurable.aemeasurable]
    change Integrable (fun z ↦ G (rankOneConfig z)) μ
    simp_rw [heq]
    exact Integrable.fintype_prod (fun v ↦ (scalarLogMoment B (t v) (ht v)).1)
  · rw [integral_map rankOneConfig_measurable.aemeasurable hm.aestronglyMeasurable]
    simp_rw [heq]
    rw [show μ = Measure.pi (fun _ : Fin f ↦ complexGaussian) from rfl,
      integral_fintype_prod_eq_prod g]
    exact Finset.prod_congr rfl (fun v _ ↦ (scalarLogMoment B (t v) (ht v)).2)

/-- Hook-RH's exact bridge at stage q=1 for the standard complex Gaussian at every place. -/
theorem archimedeanMellinBridge_rankOne (B Δ : ℕ) :
    ArchimedeanMellinBridge B Δ (rankOneGaussian f) (rankOnePolynomial B) rankOneLogRadius := by
  have hbase : (∫ Z, ‖rankOnePolynomial B Z‖ ^ 2 ∂rankOneGaussian f) =
      ∏ _ : Fin f, Real.Gamma ((B : ℝ) + 1) := by
    have h := (rankOneRawMoment B (fun _ : Fin f ↦ 0) (fun _ ↦ by positivity)).2
    simpa only [zero_mul, Finset.sum_const_zero, Real.exp_zero, mul_one, add_zero] using h
  refine ⟨?_, fun η hη ↦ ?_⟩
  · rw [hbase]
    exact Finset.prod_pos (fun _ _ ↦ Real.Gamma_pos_of_pos (by positivity))
  · have ht (v : Fin f) : 0 < (B : ℝ) + 1 + center (η 0) v := by
      simpa only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] using hη 0 v
    obtain ⟨hi, hm⟩ := rankOneRawMoment B (center (η 0)) ht
    simp only [relativeInsertion, Fin.sum_univ_one, Fin.val_zero]
    refine ⟨hi, ?_⟩
    unfold fockRelativeMoment
    simp only [relativeInsertion, Fin.sum_univ_one, Fin.val_zero]
    rw [hm, hbase, ← Finset.prod_div_distrib]
    simp [towerMellin, relativeMellin]

end RelativeFock

#print axioms RelativeFock.archimedeanMellinBridge_rankOne
