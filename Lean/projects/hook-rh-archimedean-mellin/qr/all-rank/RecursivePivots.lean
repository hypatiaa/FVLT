import RecursiveResidual
import QRAllFrame
import GaussianPiRadius

/-! The product Gamma law for the radii of the recursive Gaussian elimination. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

noncomputable section

namespace RelativeFock.QRAll

def squaredLength {n : ℕ} (x : Vec n) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem squaredLength_measurable (n : ℕ) : Measurable (@squaredLength n) := by
  unfold squaredLength
  exact Finset.measurable_sum _ fun i _ ↦
    (continuous_norm.measurable.comp (measurable_pi_apply i)).pow_const _

theorem squaredLength_preserving (n : ℕ) :
    MeasurePreserving (@squaredLength (n + 1)) (columnLaw (n + 1))
      (gammaMeasure ((n : ℝ) + 1) 1) :=
  ⟨squaredLength_measurable _, gaussianPi_squaredRadius_map n⟩

def splice {n : ℕ} (p : ℝ × (Fin n → ℝ)) : Fin (n + 1) → ℝ := Fin.cons p.1 p.2

theorem splice_measurable (n : ℕ) : Measurable (@splice n) := by
  refine Measurable.of_eval fun i ↦ ?_
  induction i using Fin.cases with
  | zero => simpa [splice] using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  | succ i =>
      change Measurable (fun p : ℝ × (Fin n → ℝ) ↦ p.2 i)
      exact (measurable_pi_apply i).comp measurable_snd

/-- Squared pivots listed from the first column to the last. -/
def pivots : (n : ℕ) → Input n → Fin n → ℝ
  | 0, _ => 0
  | n + 1, X =>
    splice (squaredLength (X 0), pivots n (residual HookRH.QRAll.frame X))

/-- The first shape is n, decreasing to one at the last column. -/
def pivotLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i : Fin n ↦ gammaMeasure ((n - i.val : ℕ) : ℝ) 1)

instance (n : ℕ) : IsProbabilityMeasure (pivotLaw n) := by
  unfold pivotLaw
  let (i : Fin n) : IsProbabilityMeasure (gammaMeasure ((n - i.val : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast Nat.sub_pos_of_lt i.isLt) zero_lt_one
  infer_instance

private theorem splice_preserving (n : ℕ) :
    MeasurePreserving (@splice n) ((gammaMeasure ((n : ℝ) + 1) 1).prod (pivotLaw n))
      (pivotLaw (n + 1)) := by
  let β : Fin (n + 1) → Measure ℝ := fun i ↦ gammaMeasure (((n + 1) - i.val : ℕ) : ℝ) 1
  let (i : Fin (n + 1)) : IsProbabilityMeasure (β i) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast Nat.sub_pos_of_lt i.isLt) zero_lt_one
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have h : MeasurePreserving e (Measure.pi β)
      ((β 0).prod (Measure.pi fun i ↦ β ((0 : Fin (n + 1)).succAbove i))) :=
    measurePreserving_piFinSuccAbove β 0
  have h₀ : β 0 = gammaMeasure ((n : ℝ) + 1) 1 := by simp [β]
  have htail : (Measure.pi fun i ↦ β ((0 : Fin (n + 1)).succAbove i)) = pivotLaw n := by
    unfold pivotLaw
    congr 1
    funext i
    simp [β, Fin.zero_succAbove]
  rw [h₀, htail] at h
  have heq : @splice n = e.symm := by
    funext p i
    induction i using Fin.cases with
    | zero => simp [splice, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    | succ i =>
        simp [splice, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [heq]
  exact h.symm e

/-- The full joint radial pushforward, proved by induction on the matrix rank. -/
theorem pivots_preserving (n : ℕ) :
    MeasurePreserving (pivots n) (ginibre n) (pivotLaw n) := by
  induction n with
  | zero =>
    refine ⟨measurable_const, ?_⟩
    have hm : Measurable (pivots 0) := measurable_const
    let : IsProbabilityMeasure (Measure.map (pivots 0) (ginibre 0)) :=
      ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    ext s hs
    rcases Set.eq_empty_or_nonempty s with rfl | hn
    · simp
    · have heq : s = Set.univ := by
        obtain ⟨x, hx⟩ := hn
        apply Set.eq_univ_of_forall
        intro y
        rwa [Subsingleton.elim y x]
      rw [heq, measure_univ, measure_univ]
  | succ n ih =>
    have hsplit := first_residual_product (@HookRH.QRAll.measurable_frame n)
    have hProd := (squaredLength_preserving n).prod ih
    exact (splice_preserving n).comp (hProd.comp hsplit)

theorem pivots_positive_ae (n : ℕ) :
    ∀ᵐ X ∂ginibre n, ∀ i, 0 < pivots n X i := by
  have hGamma (a : ℝ) : ∀ᵐ t ∂gammaMeasure a 1, (0 : ℝ) < t := by
    rw [ae_iff]
    let s : Set ℝ := {t | ¬ 0 < t}
    have hsMeas : MeasurableSet s :=
      (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ ↦ (0 : ℝ))) measurable_id).compl
    change (volume.withDensity (gammaPDF a 1)) s = 0
    rw [withDensity_apply _ hsMeas]
    have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal a 1).ennreal_ofReal
    rw [lintegral_eq_zero_iff' (μ := volume.restrict s) hm.aemeasurable]
    have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem (μ := volume) hsMeas] with t ht hs
    exact gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt hs) ht)
  rw [ae_all_iff]
  intro i
  have hi : MeasurePreserving (fun a : Fin n → ℝ ↦ a i) (pivotLaw n)
      (gammaMeasure ((n - i.val : ℕ) : ℝ) 1) := by
    unfold pivotLaw
    let (j : Fin n) : IsProbabilityMeasure (gammaMeasure ((n - j.val : ℕ) : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (by exact_mod_cast Nat.sub_pos_of_lt j.isLt) zero_lt_one
    exact measurePreserving_eval _ _
  exact (hi.comp (pivots_preserving n)).quasiMeasurePreserving.ae (hGamma _)

end RelativeFock.QRAll

#print axioms RelativeFock.QRAll.pivots_preserving
#print axioms RelativeFock.QRAll.pivots_positive_ae
