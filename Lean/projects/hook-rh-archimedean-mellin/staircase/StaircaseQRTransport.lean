import AllRankJointLaw
import BartlettMellinBridge

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open HookRH.Archimedean
open scoped Matrix BigOperators

noncomputable section

namespace RelativeFock.StaircaseQR

open RelativeFock.QRAll

/-- The entries of the matrix at every complex place are independent standard
complex Gaussians, in the original row coordinates. -/
def gaussianConfig (f q : ℕ) : Measure (FockConfig f q) :=
  Measure.pi fun _ : Fin f ↦ ginibre q

instance (f q : ℕ) : IsProbabilityMeasure (gaussianConfig f q) := by
  unfold gaussianConfig
  infer_instance

private theorem uncurry_preserving {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace E] (μ : ι → κ → Measure E) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ E).symm
      (Measure.pi fun i ↦ Measure.pi (μ i)) (Measure.pi fun ij : ι × κ ↦ μ ij.1 ij.2) := by
  let e := (MeasurableEquiv.curry ι κ E).symm
  refine ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  change ((Measure.pi fun i ↦ Measure.pi (μ i)).map e) (univ.pi s) = _
  rw [e.map_apply]
  have hpre : e ⁻¹' (univ.pi s) = univ.pi fun i ↦ univ.pi fun j ↦ s (i, j) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, e, MeasurableEquiv.coe_curry_symm,
      Function.uncurry, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun ij : ι × κ ↦ μ ij.1 ij.2 (s ij))).symm

local instance : IsProbabilityMeasure complexGaussian := complexGaussian_probability

/-- Transposing the row array gives the column-oriented Gaussian QR input law. -/
theorem transpose_preserving (q : ℕ) :
    MeasurePreserving (@columnMatrix q) (ginibre q) (ginibre q) := by
  let e := MeasurableEquiv.curry (Fin q) (Fin q) ℂ
  have hc : MeasurePreserving e.symm (ginibre q)
      (Measure.pi fun _ : Fin q × Fin q ↦ complexGaussian) :=
    uncurry_preserving (fun _ _ ↦ complexGaussian)
  let swap := MeasurableEquiv.piCongrLeft (fun _ : Fin q × Fin q ↦ ℂ)
    (Equiv.prodComm (Fin q) (Fin q))
  have hs : MeasurePreserving swap (Measure.pi fun _ : Fin q × Fin q ↦ complexGaussian)
      (Measure.pi fun _ : Fin q × Fin q ↦ complexGaussian) :=
    measurePreserving_piCongrLeft (fun _ ↦ complexGaussian) (Equiv.prodComm (Fin q) (Fin q))
  have heq : @columnMatrix q = e ∘ (swap ∘ e.symm) := by
    funext X i j
    rfl
  rw [heq]
  exact (MeasurePreserving.symm e.symm hc).comp (hs.comp hc)

private def inputAt {f q : ℕ} (Z : FockConfig f q) (v : Fin f) : Input q :=
  columnMatrix (Z v)

/-- The unitary QR factor at each place as a complex matrix. -/
def angle {f q : ℕ} (Z : FockConfig f q) : FockConfig f q :=
  fun v ↦ (factors q (inputAt Z v)).1.val

/-- The upper-triangular QR factor at each place. -/
def triangular {f q : ℕ} (Z : FockConfig f q) : FockConfig f q :=
  fun v ↦ (factors q (inputAt Z v)).2

/-- The logarithm of the squared positive diagonal, ordered from bottom to top. -/
def logRadius {f q : ℕ} (Z : FockConfig f q) (u : Fin q) (v : Fin f) : ℝ :=
  Real.log (‖triangular Z v u.rev u.rev‖ ^ 2)

private theorem inputAt_preserving {f q : ℕ} (v : Fin f) :
    MeasurePreserving (fun Z : FockConfig f q ↦ inputAt Z v)
      (gaussianConfig f q) (ginibre q) :=
  (transpose_preserving q).comp (measurePreserving_eval (fun _ : Fin f ↦ ginibre q) v)

private def angleOutput {f q : ℕ} (u : Fin f → Unitary q) : FockConfig f q :=
  fun v ↦ (u v).val

private theorem angleOutput_measurable (f q : ℕ) : Measurable (@angleOutput f q) :=
  measurable_pi_iff.mpr fun v ↦ measurable_subtype_coe.comp (measurable_pi_apply v)

/-- The pushforward of independent Haar unitaries to their matrix entries at each place. -/
def angularLaw (f q : ℕ) : Measure (FockConfig f q) :=
  (Measure.pi fun _ : Fin f ↦ haarProb (Unitary q)).map angleOutput

instance (f q : ℕ) : IsProbabilityMeasure (angularLaw f q) :=
  ⟨by rw [angularLaw, Measure.map_apply (angleOutput_measurable f q) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem angle_mem_unitary {f q : ℕ} (Z : FockConfig f q) (v : Fin f) :
    angle Z v ∈ Matrix.unitaryGroup (Fin q) ℂ :=
  (factors q (inputAt Z v)).1.property

theorem angle_measurable (f q : ℕ) : Measurable (@angle f q) := by
  apply measurable_pi_iff.mpr
  intro v
  exact measurable_subtype_coe.comp ((factors_measurable q).fst.comp (inputAt_preserving v).measurable)

theorem triangular_measurable (f q : ℕ) : Measurable (@triangular f q) := by
  apply measurable_pi_iff.mpr
  intro v
  exact (factors_measurable q).snd.comp (inputAt_preserving v).measurable

theorem expRadius_measurable (f q : ℕ) : Measurable (expRadius (@logRadius f q)) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold expRadius logRadius
  have h := (measurable_pi_apply i.1.rev).comp ((measurable_pi_apply i.1.rev).comp
    ((measurable_pi_apply i.2).comp (triangular_measurable f q)))
  exact (((h.norm).pow_const 2).log).exp

theorem positive_qr_ae (f q : ℕ) :
    ∀ᵐ Z ∂gaussianConfig f q, ∀ v : Fin f,
      Mul.mul (α := Matrix (Fin q) (Fin q) ℂ) (angle Z v) (triangular Z v) = Z v ∧
        Matrix.IsUpperTriangular (triangular Z v) ∧
        (∀ i, ∃ r : ℝ, 0 < r ∧ triangular Z v i i = (r : ℂ)) := by
  rw [ae_all_iff]
  intro v
  filter_upwards [(inputAt_preserving v).quasiMeasurePreserving.ae (QRAll.positive_qr_ae q)] with Z h
  exact h

private def radialFold {f q : ℕ} (r : Fin f → Fin q → ℝ) : RadiusConfig f q :=
  fun i ↦ r i.2 i.1.rev

private theorem radialFold_preserving (f q : ℕ) :
    MeasurePreserving (@radialFold f q) (Measure.pi fun _ : Fin f ↦ pivotLaw q)
      (bartlettLaw f q) := by
  let β (i : Fin f × Fin q) := gammaMeasure ((q - i.2.val : ℕ) : ℝ) 1
  let (i : Fin f) (j : Fin q) : IsProbabilityMeasure (β (i, j)) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast Nat.sub_pos_of_lt j.isLt) zero_lt_one
  have hu : MeasurePreserving (MeasurableEquiv.curry (Fin f) (Fin q) ℝ).symm
      (Measure.pi fun _ : Fin f ↦ pivotLaw q) (Measure.pi β) :=
    uncurry_preserving (fun i j ↦ β (i, j))
  let e : Fin q × Fin f ≃ Fin f × Fin q :=
    (Equiv.prodComm (Fin q) (Fin f)).trans ((Equiv.refl (Fin f)).prodCongr Fin.revPerm)
  have hr := measurePreserving_piCongrLeft (α := fun _ : Fin q × Fin f ↦ ℝ)
    (fun i ↦ β (e i)) e.symm
  have hsrc : (Measure.pi fun i ↦ β (e (e.symm i))) = Measure.pi β := by simp
  have hdst : (Measure.pi fun i ↦ β (e i)) = bartlettLaw f q := by
    unfold bartlettLaw
    congr 1
    funext i
    have h : q - i.1.rev.val = i.1.val + 1 := by
      simp only [Fin.val_rev]
      omega
    change gammaMeasure ((q - i.1.rev.val : ℕ) : ℝ) 1 = gammaMeasure (bartlettShape i) 1
    rw [h, Nat.cast_add, Nat.cast_one]
    rfl
  rw [hsrc, hdst] at hr
  have heq : @radialFold f q =
      MeasurableEquiv.piCongrLeft (fun _ : Fin q × Fin f ↦ ℝ) e.symm ∘
        (MeasurableEquiv.curry (Fin f) (Fin q) ℝ).symm := by
    funext r i
    have happly := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ ↦ ℝ)
      ((MeasurableEquiv.curry (Fin f) (Fin q) ℝ).symm r) (e i)
    rw [Equiv.symm_apply_apply] at happly
    exact happly.symm
  rw [heq]
  exact hr.comp hu

private theorem angleOutput_preserving (f q : ℕ) :
    MeasurePreserving (@angleOutput f q)
      (Measure.pi fun _ : Fin f ↦ haarProb (Unitary q)) (angularLaw f q) :=
  (angleOutput_measurable f q).measurePreserving _

private def placeJoint {f q : ℕ} (Z : FockConfig f q) (v : Fin f) :=
  joint q (inputAt Z v)

private theorem placeJoint_preserving (f q : ℕ) :
    MeasurePreserving (@placeJoint f q) (gaussianConfig f q)
      (Measure.pi fun _ : Fin f ↦ (haarProb (Unitary q)).prod (pivotLaw q)) :=
  measurePreserving_pi _ _ fun _ ↦
    (⟨joint_measurable q, qr_joint_haar_gamma q⟩ : MeasurePreserving (joint q) _ _).comp
      (transpose_preserving q)

theorem expRadius_eq_squared_diagonal_ae (f q : ℕ) :
    ∀ᵐ Z ∂gaussianConfig f q, ∀ i : Fin q × Fin f,
      expRadius logRadius Z i = ‖triangular Z i.2 i.1.rev i.1.rev‖ ^ 2 := by
  rw [ae_all_iff]
  intro i
  filter_upwards [(inputAt_preserving i.2).quasiMeasurePreserving.ae (pivots_positive_ae q)]
    with Z hp
  have hpos := hp i.1.rev
  rw [pivots_eq_squared_diagonal] at hpos
  exact Real.exp_log hpos

/-- The actual Gaussian input and its positive QR produce independent Haar
angles and unit-rate Bartlett radii, in the staircase order at all places. -/
theorem joint_law (f q : ℕ) :
    Measure.map (fun Z ↦ (angle Z, expRadius logRadius Z)) (gaussianConfig f q) =
      (angularLaw f q).prod (bartlettLaw f q) := by
  have h := ((angleOutput_preserving f q).prod (radialFold_preserving f q)).comp
    ((measurePreserving_arrowProdEquivProdArrow (Unitary q) (Fin q → ℝ) (Fin f)
      (fun _ ↦ haarProb (Unitary q)) (fun _ ↦ pivotLaw q)).comp (placeJoint_preserving f q))
  refine (Measure.map_congr ?_).trans h.map_eq
  filter_upwards [expRadius_eq_squared_diagonal_ae f q] with Z hZ
  refine Prod.ext rfl ?_
  funext i
  exact (hZ i).trans (pivots_eq_squared_diagonal q (inputAt Z i.2) i.1.rev).symm

end RelativeFock.StaircaseQR
