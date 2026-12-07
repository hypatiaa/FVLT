import GaussianFischer
import HighestPolyStaircaseMellin
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A complex marked pairing, its diagonal Mellin readout, and transport by an adjoint. -/

open MeasureTheory

noncomputable section

namespace RelativeFock

variable {S : Type*} [MeasurableSpace S]

/-- Insert a real radial weight between two complex test vectors. -/
def markedGaussianPair (μ : Measure S) (w : S → ℝ) (P Q : S → ℂ) : ℂ :=
  ∫ z, (w z : ℂ) * (star (P z) * Q z) ∂μ

/-- The off-diagonal integrability follows from the two actual diagonal
integrability bounds under the same radial insertion. -/
theorem integrable_markedGaussianPair (μ : Measure S) (w : S → ℝ) (P Q : S → ℂ)
    (hw : Measurable w) (hP : Measurable P) (hQ : Measurable Q) (hn : ∀ z, 0 ≤ w z)
    (hp : Integrable (fun z ↦ w z * ‖P z‖ ^ 2) μ)
    (hq : Integrable (fun z ↦ w z * ‖Q z‖ ^ 2) μ) :
    Integrable (fun z ↦ (w z : ℂ) * (star (P z) * Q z)) μ := by
  apply (hp.add hq).mono' (by fun_prop)
  apply ae_of_all
  intro z
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn z),
    Pi.add_apply]
  have hb : ‖P z‖ * ‖Q z‖ ≤ ‖P z‖ ^ 2 + ‖Q z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖P z‖ - ‖Q z‖), mul_nonneg (norm_nonneg (P z)) (norm_nonneg (Q z))]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hb (hn z)

theorem markedGaussianPair_const_mul (μ : Measure S) (w : S → ℝ) (P Q : S → ℂ) (c : ℂ) :
    markedGaussianPair μ w P (fun z ↦ c * Q z) = c * markedGaussianPair μ w P Q := by
  unfold markedGaussianPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun _ ↦ by ring)

theorem markedGaussianPair_self (μ : Measure S) (w : S → ℝ) (P : S → ℂ) :
    markedGaussianPair μ w P P = ((∫ z, ‖P z‖ ^ 2 * w z ∂μ : ℝ) : ℂ) := by
  unfold markedGaussianPair
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change (w z : ℂ) * (star (P z) * P z) = ((‖P z‖ ^ 2 * w z : ℝ) : ℂ)
  rw [show star (P z) * P z = (‖P z‖ : ℂ) ^ 2 from Complex.conj_mul' _]
  push_cast
  ring

theorem markedGaussianPair_unmarked {ι : Type*} [Fintype ι] (P Q : MvPolynomial ι ℂ) :
    markedGaussianPair (gaussianEntryLaw ι) (fun _ ↦ 1)
      (fun z ↦ MvPolynomial.eval z P) (fun z ↦ MvPolynomial.eval z Q) = fischer P Q := by
  simpa [markedGaussianPair] using (gaussian_fischer P Q).2

/-- A genuinely complex off-diagonal readout on the staircase line. Its coefficient
is the same normalized Gamma ratio as in the real Mellin theorem. -/
theorem marked_staircase_line {f q : ℕ} {N : Fin f → ℕ}
    (B Δ : ℕ) (P : AmbientSamples N → ℂ)
    (logRadius : AmbientSamples N → Fin q → Fin f → ℝ)
    (h : AmbientMellinBridge B Δ P logRadius)
    (η : ℕ → Fin f → ℝ)
    (hη : ∀ u : Fin q, ∀ v : Fin f,
      0 < (B : ℝ) + 1 + (Δ : ℝ) * u.val + center (η u.val) v)
    (c : ℂ) :
    markedGaussianPair (ambientGaussian N) (fun Z ↦ relativeInsertion (logRadius Z) η)
        P (fun z ↦ c * P z) / ((∫ z, ‖P z‖ ^ 2 ∂ambientGaussian N : ℝ) : ℂ) =
      c * (towerMellin (B : ℝ) (Δ : ℝ) q η : ℂ) := by
  rw [markedGaussianPair_const_mul, markedGaussianPair_self, mul_div_assoc]
  congr 1
  exact_mod_cast (h.2 η hη).2

open HookRH.PinnedStaircaseArithmetic RelativeFock.StaircaseQR in
/-- The complex readout on the exact negative staircase proved in the preceding
package, on the original ambient samples. -/
theorem negativeColumns_marked_staircase {f : ℕ}
    (D : Data) (weight : Fin f → ℕ) (n j : ℕ) (hj : j ≤ D.m) (hn : n + 1 = D.m - j)
    (η : ℕ → Fin f → ℝ)
    (hη : ∀ u : Fin (n + 1), ∀ v : Fin f,
      0 < ((D.halfGap - D.t / 2 - 1 : ℕ) : ℝ) + 1 + (D.gap : ℝ) * u.val + center (η u.val) v)
    (c : ℂ) :
    let N : Fin f → ℕ := fun _ ↦ D.ambientRank
    let P := ambientHighestPoly N (fun v ↦ D.colsMinus j (weight v))
    let ρ := logRadius (q := n + 1) ∘
      leadingSamples (fun _ : Fin f ↦ (hn.trans_lt (D.activeRank_lt_ambient j)).le)
    markedGaussianPair (ambientGaussian N) (fun Z ↦ relativeInsertion (ρ Z) η)
        P (fun z ↦ c * P z) / ((∫ z, ‖P z‖ ^ 2 ∂ambientGaussian N : ℝ) : ℂ) =
      c * (towerMellin ((D.halfGap - D.t / 2 - 1 : ℕ) : ℝ) (D.gap : ℝ) (n + 1) η : ℂ) := by
  exact marked_staircase_line _ _ _ _ (negativeColumns_gaussian_mellin D weight n j hj hn) η hη c

section Glue

variable {A E F I X : Type*} [MeasurableSpace X] [Fintype I]
  [AddCommGroup A] [Module ℂ A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The verified adjoint step. A pointwise match for the input probe transports
through glue with the original quotient measure, choice coefficient, and outer scalar. -/
theorem marked_pairing_through_glue
    (ν : Measure X) (period : A →ₗ[ℂ] E) (glue : E →ₗ[ℂ] F)
    (y : A) (ξ : F) (source : E → I → X → ℂ) (candidate : E → I → X → ℂ)
    (form : X → ℂ) (choice : I → X → ℂ) (factor : I → ℂ)
    (sourcePeriod : ∀ ζ, inner ℂ ζ (period y) =
      ∑ i, factor i * ∫ g, form g * choice i g * source ζ i g ∂ν)
    (hmatch : ∀ i, source (glue.adjoint ξ) i =ᵐ[ν] candidate (glue.adjoint ξ) i) :
    inner ℂ ξ (glue (period y)) =
      ∑ i, factor i * ∫ g, form g * choice i g * candidate (glue.adjoint ξ) i g ∂ν := by
  rw [← LinearMap.adjoint_inner_left, sourcePeriod]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply integral_congr_ae
  filter_upwards [hmatch i] with g hg
  rw [hg]

end Glue

end RelativeFock
