import QRAllFrame
import AllRankQRBlock
import RecursiveResidual

open scoped Matrix

namespace RelativeFock.QRAll

open HookRH.QR

noncomputable section

/-- The recursively assembled unitary and upper-triangular factors. Each step
fixes the first column with its measurable frame and recurses on the residual. -/
def factors : (n : ℕ) → Input n → Unitary n × Mat n
  | 0, _ => (1, 1)
  | n + 1, x =>
    let W := HookRH.QRAll.frame (x 0)
    let y := residual HookRH.QRAll.frame x
    let lower := factors n y
    (W * liftUnitary lower.1,
      headBlock (HookRH.QRAll.radius (x 0) : ℂ)
        (fun j => (W.valᴴ * columnMatrix x) 0 j.succ) lower.2)

@[simp]
theorem factors_diag_zero {n : ℕ} (x : Input (n + 1)) :
    (factors (n + 1) x).2 0 0 = (HookRH.QRAll.radius (x 0) : ℂ) := rfl

@[simp]
theorem factors_diag_succ {n : ℕ} (x : Input (n + 1)) (i : Fin n) :
    (factors (n + 1) x).2 i.succ i.succ =
      (factors n (residual HookRH.QRAll.frame x)).2 i i := rfl

theorem columnMatrix_measurable (n : ℕ) : Measurable (@columnMatrix n) :=
  Measurable.of_eval_matrix _ fun i j => (measurable_pi_apply i).comp (measurable_pi_apply j)

private theorem firstFrame_measurable (n : ℕ) :
    Measurable (fun x : Input (n + 1) => HookRH.QRAll.frame (x 0)) :=
  HookRH.QRAll.measurable_frame.comp (measurable_pi_apply 0)

private theorem topRow_measurable (n : ℕ) :
    Measurable (fun x : Input (n + 1) => fun j : Fin n =>
      ((HookRH.QRAll.frame (x 0)).valᴴ * columnMatrix x) 0 j.succ) := by
  have hW := measurable_subtype_coe.comp (firstFrame_measurable n)
  apply Measurable.of_eval
  intro j
  change Measurable (fun x : Input (n + 1) =>
    ∑ k, star ((HookRH.QRAll.frame (x 0)).val k 0) * columnMatrix x k j.succ)
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (Complex.continuous_conj.measurable.comp (hW.eval_matrix (i := k) (j := 0))).mul
    ((columnMatrix_measurable (n + 1)).eval_matrix (i := k) (j := j.succ))

private theorem measurable_unitary_mul {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Unitary n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x * g x) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ =>
    (hf.subtype_val.eval_matrix (i := i) (j := k)).mul
      (hg.subtype_val.eval_matrix (i := k) (j := j))

theorem factors_measurable (n : ℕ) : Measurable (factors n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hy := residual_measurable (n := n) HookRH.QRAll.measurable_frame
    have hlower := ih.comp hy
    have hQ := liftUnitary_measurable.comp hlower.fst
    have hr : Measurable (fun x : Input (n + 1) =>
        (HookRH.QRAll.radius (x 0) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (HookRH.QRAll.continuous_radius.measurable.comp (measurable_pi_apply 0))
    exact (measurable_unitary_mul (firstFrame_measurable n) hQ).prodMk
      (headBlock_measurable hr (topRow_measurable n) hlower.snd)

theorem factors_isUpper (n : ℕ) (x : Input n) : (factors n x).2.IsUpperTriangular := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    exact headBlock_isUpper (ih (residual HookRH.QRAll.frame x)) _ _

theorem columnMatrix_residual_eq_tailBlock {n : ℕ}
    (F : Vec (n + 1) → Unitary (n + 1)) (x : Input (n + 1)) :
    columnMatrix (residual F x) = tailBlock ((F (x 0)).valᴴ * columnMatrix x) := by
  ext i j
  rfl

/-- Once all computed pivots are positive, the recursively assembled factors
multiply to the input matrix in ordinary row-column order. -/
theorem factorizes_of_positive (n : ℕ) (x : Input n)
    (hpos : ∀ i, ∃ r : ℝ, 0 < r ∧ (factors n x).2 i i = (r : ℂ)) :
    (factors n x).1.val * (factors n x).2 = columnMatrix x := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    have hr : HookRH.QRAll.radius (x 0) ≠ 0 := by
      obtain ⟨r, hr, heq⟩ := hpos 0
      rw [factors_diag_zero] at heq
      have h := Complex.ofReal_injective heq
      linarith
    let W := HookRH.QRAll.frame (x 0)
    let y := residual HookRH.QRAll.frame x
    have hcol (i : Fin (n + 1)) :
        columnMatrix x i 0 = W.val i 0 * (HookRH.QRAll.radius (x 0) : ℂ) := by
      have hr' : (HookRH.QRAll.radius (x 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      change x 0 i = (HookRH.QRAll.frame (x 0)).val i 0 * (HookRH.QRAll.radius (x 0) : ℂ)
      rw [HookRH.QRAll.frame_first_column _ hr, HookRH.QRAll.normalized, div_mul_cancel₀ _ hr']
    have htail : (factors n y).1.val * (factors n y).2 =
        tailBlock (W.valᴴ * columnMatrix x) := by
      rw [← columnMatrix_residual_eq_tailBlock HookRH.QRAll.frame x]
      exact ih y (fun i => hpos i.succ)
    exact assemble_positive_qr W (columnMatrix x) _ hcol _ _ htail

end

end RelativeFock.QRAll
