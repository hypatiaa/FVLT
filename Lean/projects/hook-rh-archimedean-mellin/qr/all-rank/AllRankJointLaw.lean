import RecursivePivots
import RecursiveFactors
import AllRankUnitaryCompact
import HaarTensorization
import PositiveQR

/-! The complex Gaussian positive-QR joint Haar and Gamma law in every rank. -/

open MeasureTheory MeasureTheory.Measure HookRH.Archimedean
open scoped Matrix

noncomputable section

namespace RelativeFock.QRAll

theorem pivots_eq_squared_diagonal (n : ℕ) (X : Input n) (i : Fin n) :
    pivots n X i = ‖(factors n X).2 i i‖ ^ 2 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [factors_diag_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (HookRH.QRAll.radius_nonneg _), HookRH.QRAll.radius_sq]
      rfl
    | succ i => exact ih (residual HookRH.QRAll.frame X) i

theorem diagonal_real_nonneg (n : ℕ) (X : Input n) (i : Fin n) :
    ∃ r : ℝ, 0 ≤ r ∧ (factors n X).2 i i = (r : ℂ) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact ⟨HookRH.QRAll.radius (X 0), HookRH.QRAll.radius_nonneg _, factors_diag_zero X⟩
    | succ i => exact ih (residual HookRH.QRAll.frame X) i

def HasPositiveDiagonal (n : ℕ) (X : Input n) : Prop :=
  ∀ i, ∃ r : ℝ, 0 < r ∧ (factors n X).2 i i = (r : ℂ)

theorem positive_diagonal_ae (n : ℕ) :
    ∀ᵐ X ∂ginibre n, HasPositiveDiagonal n X := by
  filter_upwards [pivots_positive_ae n] with X h
  intro i
  obtain ⟨r, hr, hm⟩ := diagonal_real_nonneg n X i
  refine ⟨r, lt_of_le_of_ne hr ?_, hm⟩
  intro hz
  have h' := h i
  rw [pivots_eq_squared_diagonal, hm, ← hz, Complex.ofReal_zero, norm_zero] at h'
  norm_num at h'

/-- The actual recursive factors give positive QR of the original columns
outside a null set. -/
theorem positive_qr_ae (n : ℕ) :
    ∀ᵐ X ∂ginibre n, (factors n X).1.val * (factors n X).2 = columnMatrix X ∧
      (factors n X).2.IsUpperTriangular ∧ HasPositiveDiagonal n X := by
  filter_upwards [positive_diagonal_ae n] with X hp
  exact ⟨factorizes_of_positive n X hp, factors_isUpper n X, hp⟩

def joint (n : ℕ) (X : Input n) : Unitary n × (Fin n → ℝ) := ((factors n X).1, pivots n X)

theorem joint_measurable (n : ℕ) : Measurable (joint n) :=
  (factors_measurable n).fst.prodMk (pivots_preserving n).measurable

private def rotateInput {n : ℕ} (U : Unitary n) (X : Input n) : Input n :=
  fun j ↦ Matrix.mulVec U.val (X j)

private theorem rotateInput_preserving {n : ℕ} (U : Unitary n) :
    MeasurePreserving (rotateInput U) (ginibre n) (ginibre n) := by
  have hU : MeasurePreserving (Matrix.mulVec U.val) (columnLaw n) (columnLaw n) :=
    gaussianPi_unitary_preserving U
  exact measurePreserving_pi _ _ (fun _ : Fin n ↦ hU)

private theorem columnMatrix_rotate {n : ℕ} (U : Unitary n) (X : Input n) :
    columnMatrix (rotateInput U X) = U.val * columnMatrix X := by
  ext i j
  rfl

private def rotateOutput {n : ℕ} (U : Unitary n) (p : Unitary n × (Fin n → ℝ)) :
    Unitary n × (Fin n → ℝ) := (U * p.1, p.2)

private theorem rotateOutput_measurable {n : ℕ} (U : Unitary n) :
    Measurable (rotateOutput U) := by
  have h : Continuous (fun V : Unitary n ↦ U * V) := continuous_const.mul continuous_id
  exact (h.measurable.comp measurable_fst).prodMk measurable_snd

private theorem joint_equivariant {n : ℕ} (U : Unitary n) :
    joint n ∘ rotateInput U =ᵐ[ginibre n] rotateOutput U ∘ joint n := by
  have hrot := (rotateInput_preserving U).quasiMeasurePreserving.ae (positive_diagonal_ae n)
  filter_upwards [positive_diagonal_ae n, hrot] with X hx hr
  let Y := rotateInput U X
  have hM :
      (factors n Y).1.val * (factors n Y).2 = (U * (factors n X).1).val * (factors n X).2 := by
    rw [factorizes_of_positive n Y hr]
    change columnMatrix (rotateInput U X) = (U.val * (factors n X).1.val) * (factors n X).2
    rw [mul_assoc, factorizes_of_positive n X hx, columnMatrix_rotate]
  obtain ⟨hQ, hR⟩ := HookRH.QR.positive_qr_unique
    (factors n Y).1.property (U * (factors n X).1).property
    (factors_isUpper n Y) (factors_isUpper n X) hr hx hM
  change ((factors n Y).1, pivots n Y) = (U * (factors n X).1, pivots n X)
  congr 1
  · exact Subtype.ext hQ
  · funext i
    rw [pivots_eq_squared_diagonal, pivots_eq_squared_diagonal, hR]

/-- For every finite rank, positive QR of the actual standard complex Gaussian
matrix has a Haar unitary factor independent of all squared diagonal entries.
The diagonal shapes are n, n−1, ..., 1 in top-to-bottom order, at rate one. -/
theorem qr_joint_haar_gamma (n : ℕ) :
    Measure.map (joint n) (ginibre n) = (haarProb (Unitary n)).prod (pivotLaw n) := by
  let μ := Measure.map (joint n) (ginibre n)
  let : IsFiniteMeasure μ := (ginibre n).isFiniteMeasure_map (joint n)
  have hleft (U : Unitary n) : Measure.map (rotateOutput U) μ = μ := by
    change Measure.map (rotateOutput U) (Measure.map (joint n) (ginibre n)) = _
    rw [Measure.map_map (rotateOutput_measurable U) (joint_measurable n),
      Measure.map_congr (joint_equivariant U).symm,
      ← Measure.map_map (joint_measurable n) (rotateInput_preserving U).measurable,
      (rotateInput_preserving U).map_eq]
  have h := eq_haarProb_prod_map_snd_of_leftInvariant (Unitary n) μ hleft
  have hS : Measure.map Prod.snd μ = pivotLaw n := by
    change Measure.map Prod.snd (Measure.map (joint n) (ginibre n)) = _
    rw [Measure.map_map measurable_snd (joint_measurable n)]
    exact (pivots_preserving n).map_eq
  rwa [hS] at h

/-- Fix the first column of a Gaussian input in the next rank. The actual
residual QR has the joint law already proved at the smaller rank. -/
theorem residual_joint_given_first (n : ℕ) (x : Vec (n + 1)) :
    Measure.map (joint n ∘ rotateTail (HookRH.QRAll.frame x))
      (Measure.pi fun _ : Fin n ↦ columnLaw (n + 1)) =
      (haarProb (Unitary n)).prod (pivotLaw n) := by
  have h := rotateTail_preserving (HookRH.QRAll.frame x)
  rw [← Measure.map_map (joint_measurable n) h.measurable, h.map_eq]
  exact qr_joint_haar_gamma n

end RelativeFock.QRAll

#print axioms RelativeFock.QRAll.positive_qr_ae
#print axioms RelativeFock.QRAll.pivots_eq_squared_diagonal
#print axioms RelativeFock.QRAll.qr_joint_haar_gamma
#print axioms RelativeFock.QRAll.residual_joint_given_first
