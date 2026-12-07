import ResidualGaussianThree
import QR3Frame

/-! Glue the checked rank-two QR to the measurable first-column frame. -/

open MeasureTheory MeasureTheory.Measure
open HookRH.QR3
open scoped Matrix

noncomputable section

namespace RelativeFock.QR3

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

def headBlock (r a b : ℂ) (S : Mat₂) : Mat :=
  !![r, a, b; 0, S 0 0, S 0 1; 0, S 1 0, S 1 1]

private theorem block_star (S : Mat₂) :
    (headBlock 1 0 0 S)ᴴ = headBlock 1 0 0 Sᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [headBlock]

theorem liftBlock_mul (Q S : Mat₂) (r a b : ℂ) :
    headBlock 1 0 0 Q * headBlock r a b S = headBlock r a b (Q * S) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [headBlock, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem headBlock_one : headBlock 1 0 0 (1 : Mat₂) = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [headBlock, Fin.reduceEq]

def liftUnitary (Q : UnitaryTwo) : UnitaryThree :=
  ⟨headBlock 1 0 0 Q.val, Matrix.mem_unitaryGroup_iff'.mpr <| by
    have hQ := Matrix.mem_unitaryGroup_iff'.mp Q.property
    change Q.valᴴ * Q.val = 1 at hQ
    change (headBlock 1 0 0 Q.val)ᴴ * headBlock 1 0 0 Q.val = 1
    rw [block_star, liftBlock_mul, hQ, headBlock_one]⟩

theorem liftUnitary_measurable : Measurable liftUnitary := by
  have hentry (a b : Fin 2) : Measurable (fun Q : UnitaryTwo ↦ Q.val a b) := by
    have hrow : Measurable (fun Q : UnitaryTwo ↦ Q.val a) :=
      (measurable_pi_apply a).comp measurable_subtype_coe
    exact (measurable_pi_apply b).comp hrow
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact measurable_const
    | exact hentry 0 0
    | exact hentry 0 1
    | exact hentry 1 0
    | exact hentry 1 1

def columns (x y z : Vec) : Mat :=
  !![x 0, y 0, z 0; x 1, y 1, z 1; x 2, y 2, z 2]

theorem mul_columns (M : Mat) (x y z : Vec) :
    M * columns x y z = columns (M *ᵥ x) (M *ᵥ y) (M *ᵥ z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columns, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

def rotateColumn (x v : Vec) : Vec := (frame x).valᴴ *ᵥ v

private theorem rotate_first (x : Vec) (hx : radius3 x ≠ 0) :
    rotateColumn x x = ![(radius3 x : ℂ), 0, 0] := by
  let e : Vec := ![(radius3 x : ℂ), 0, 0]
  have hxC : (radius3 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hfirst : (frame x).val *ᵥ e = x := by
    ext i
    simp [e, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      frame_first_column x hx i, hxC]
  have hF := Matrix.mem_unitaryGroup_iff'.mp (frame x).property
  change (frame x).valᴴ * (frame x).val = 1 at hF
  change (frame x).valᴴ *ᵥ x = e
  calc
    _ = (frame x).valᴴ *ᵥ ((frame x).val *ᵥ e) := congrArg _ hfirst.symm
    _ = e := by rw [Matrix.mulVec_mulVec, hF, Matrix.one_mulVec]

def residualInput (p : Input) : GinibreTwoInput := residualColumns (frame p.1) p.2

def angular (p : Input) : UnitaryThree := frame p.1 * liftUnitary (qrAngular (residualInput p))

def residualR (p : Input) : Mat₂ :=
  HookRH.QR2.rFactor (pairVec (residualInput p).1) (pairVec (residualInput p).2)

def triangular (p : Input) : Mat :=
  headBlock (radius3 p.1) (rotateColumn p.1 p.2.1 0) (rotateColumn p.1 p.2.2 0) (residualR p)

def Regular (p : Input) : Prop :=
  radius3 p.1 ≠ 0 ∧
    HookRH.QR2.radius (pairVec (residualInput p).1) ≠ 0 ∧
    HookRH.QR2.residual (pairVec (residualInput p).1) (pairVec (residualInput p).2) ≠ 0

theorem angular_mul_triangular (p : Input) (hp : Regular p) :
    (angular p).val * triangular p = columns p.1 p.2.1 p.2.2 := by
  have hF := Matrix.mem_unitaryGroup_iff.mp (frame p.1).property
  change (frame p.1).val * (frame p.1).valᴴ = 1 at hF
  have hQ₂ : (qrAngular (residualInput p)).val * residualR p =
      HookRH.QR2.columns (pairVec (residualInput p).1) (pairVec (residualInput p).2) := by
    change (HookRH.QR2.unitaryFactor (pairVec (residualInput p).1, pairVec (residualInput p).2)).val *
      residualR p = _
    rw [HookRH.QR2.unitaryFactor_val_of_regular _ _ hp.2.1 hp.2.2]
    exact HookRH.QR2.qFactor_mul_rFactor _ _ hp.2.1 hp.2.2
  have hblock :
      headBlock (radius3 p.1) (rotateColumn p.1 p.2.1 0) (rotateColumn p.1 p.2.2 0)
        (HookRH.QR2.columns (pairVec (residualInput p).1) (pairVec (residualInput p).2)) =
      columns ![(radius3 p.1 : ℂ), 0, 0] (rotateColumn p.1 p.2.1) (rotateColumn p.1 p.2.2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change ((frame p.1).val * headBlock 1 0 0 (qrAngular (residualInput p)).val) * triangular p = _
  rw [mul_assoc, triangular, liftBlock_mul, hQ₂, hblock, ← rotate_first p.1 hp.1]
  change (frame p.1).val * columns ((frame p.1).valᴴ *ᵥ p.1)
    ((frame p.1).valᴴ *ᵥ p.2.1) ((frame p.1).valᴴ *ᵥ p.2.2) = _
  rw [← mul_columns, ← mul_assoc, hF, one_mul]

theorem triangular_isUpper (p : Input) : (triangular p).IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [triangular, headBlock, residualR, HookRH.QR2.rFactor]

theorem triangular_diag_pos (p : Input) (hp : Regular p) (i : Fin 3) :
    ∃ r : ℝ, 0 < r ∧ triangular p i i = (r : ℂ) := by
  fin_cases i
  · exact ⟨radius3 p.1, lt_of_le_of_ne (radius3_nonneg _) hp.1.symm, rfl⟩
  · exact ⟨HookRH.QR2.radius (pairVec (residualInput p).1),
      lt_of_le_of_ne (HookRH.QR2.radius_nonneg _) hp.2.1.symm, rfl⟩
  · exact ⟨‖HookRH.QR2.residual (pairVec (residualInput p).1) (pairVec (residualInput p).2)‖,
      norm_pos_iff.mpr hp.2.2, rfl⟩

theorem radius3_sq (x : Vec) : radius3 x ^ 2 = firstSquared x := by
  unfold radius3 firstSquared squaredRadius
  rw [Real.sq_sqrt (by positivity)]

def radii (p : Input) : (ℝ × ℝ) × ℝ := (qrRadii (residualInput p), firstSquared p.1)

theorem radii_eq_diagonal (p : Input) :
    radii p = ((‖triangular p 2 2‖ ^ 2, ‖triangular p 1 1‖ ^ 2), ‖triangular p 0 0‖ ^ 2) := by
  unfold radii
  rw [qrRadii_eq_squared_diagonal]
  change ((‖residualR p 1 1‖ ^ 2, ‖residualR p 0 0‖ ^ 2), firstSquared p.1) =
    ((‖residualR p 1 1‖ ^ 2, ‖residualR p 0 0‖ ^ 2), ‖(radius3 p.1 : ℂ)‖ ^ 2)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radius3_nonneg _), radius3_sq]

end RelativeFock.QR3

#print axioms RelativeFock.QR3.angular_mul_triangular
#print axioms RelativeFock.QR3.triangular_isUpper
#print axioms RelativeFock.QR3.triangular_diag_pos
#print axioms RelativeFock.QR3.radii_eq_diagonal
