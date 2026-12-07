import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

open scoped Matrix

namespace HookRH.QR3

noncomputable section

abbrev Vec3 := Fin 3 → ℂ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

private def pairRadius (a b : ℂ) : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)

private def radius01 (x : Vec3) : ℝ := pairRadius (x 0) (x 1)

/-- The Euclidean length of a vector in the coordinate representation. -/
def radius3 (x : Vec3) : ℝ := Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2)

theorem radius3_nonneg (x : Vec3) : 0 ≤ radius3 x := Real.sqrt_nonneg _

private theorem radius01_nonneg (x : Vec3) : 0 ≤ radius01 x := Real.sqrt_nonneg _

private theorem pairRadius_sq_complex (a b : ℂ) :
    (pairRadius a b : ℂ) ^ 2 = starRingEnd ℂ a * a + starRingEnd ℂ b * b := by
  rw [Complex.conj_mul', Complex.conj_mul']
  have h : pairRadius a b ^ (2 : ℕ) = ‖a‖ ^ (2 : ℕ) + ‖b‖ ^ (2 : ℕ) :=
    Real.sq_sqrt (by positivity)
  exact_mod_cast h

private theorem pair_normalized (a b : ℂ) (h : pairRadius a b ≠ 0) :
    starRingEnd ℂ (a / (pairRadius a b : ℂ)) * (a / (pairRadius a b : ℂ)) +
      starRingEnd ℂ (b / (pairRadius a b : ℂ)) * (b / (pairRadius a b : ℂ)) = 1 := by
  have hs : (pairRadius a b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  simp only [map_div₀, Complex.conj_ofReal]
  field_simp
  rw [← pairRadius_sq_complex]

private theorem pairRadius_eq_zero_iff (a b : ℂ) : pairRadius a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hs : pairRadius a b ^ (2 : ℕ) = ‖a‖ ^ (2 : ℕ) + ‖b‖ ^ (2 : ℕ) :=
      Real.sq_sqrt (by positivity)
    rw [h, zero_pow (by decide)] at hs
    have ha : ‖a‖ = 0 := by nlinarith [sq_nonneg ‖b‖, norm_nonneg a]
    have hb : ‖b‖ = 0 := by nlinarith [sq_nonneg ‖a‖, norm_nonneg b]
    exact ⟨norm_eq_zero.mp ha, norm_eq_zero.mp hb⟩
  · rintro ⟨rfl, rfl⟩
    simp [pairRadius]

theorem radius3_eq_zero_iff (x : Vec3) : radius3 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : radius3 x ^ (2 : ℕ) = ‖x 0‖ ^ (2 : ℕ) + ‖x 1‖ ^ (2 : ℕ) + ‖x 2‖ ^ (2 : ℕ) :=
      Real.sq_sqrt (by positivity)
    rw [h, zero_pow (by decide)] at hs
    have h₀ : ‖x 0‖ = 0 := by nlinarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖, norm_nonneg (x 0)]
    have h₁ : ‖x 1‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 2‖, norm_nonneg (x 1)]
    have h₂ : ‖x 2‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, norm_nonneg (x 2)]
    funext i
    fin_cases i
    · exact norm_eq_zero.mp h₀
    · exact norm_eq_zero.mp h₁
    · exact norm_eq_zero.mp h₂
  · rintro rfl
    simp [radius3]

private theorem pairRadius_radius01 (x : Vec3) :
    pairRadius (radius01 x : ℂ) (x 2) = radius3 x := by
  have h : radius01 x ^ (2 : ℕ) = ‖x 0‖ ^ (2 : ℕ) + ‖x 1‖ ^ (2 : ℕ) :=
    Real.sq_sqrt (by positivity)
  simp only [pairRadius, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radius01_nonneg x),
    h, radius3]

private def givens01 (a b : ℂ) : Mat3 :=
  !![a, -(starRingEnd ℂ b), 0; b, starRingEnd ℂ a, 0; 0, 0, 1]

private def givens02 (a b : ℂ) : Mat3 :=
  !![a, 0, -(starRingEnd ℂ b); 0, 1, 0; b, 0, starRingEnd ℂ a]

private theorem givens01_mem_unitary (a b : ℂ)
    (h : starRingEnd ℂ a * a + starRingEnd ℂ b * b = 1) :
    givens01 a b ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [givens01, Matrix.mul_apply, Fin.sum_univ_three, h]
  all_goals first | rw [add_comm, mul_comm a, mul_comm b, h] | ring

private theorem givens02_mem_unitary (a b : ℂ)
    (h : starRingEnd ℂ a * a + starRingEnd ℂ b * b = 1) :
    givens02 a b ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [givens02, Matrix.mul_apply, Fin.sum_univ_three, h]
  all_goals first | rw [add_comm, mul_comm a, mul_comm b, h] | ring

private def plane01 (x : Vec3) : Mat3 :=
  if radius01 x = 0 then 1 else givens01 (x 0 / (radius01 x : ℂ)) (x 1 / (radius01 x : ℂ))

private def plane02 (x : Vec3) : Mat3 :=
  givens02 ((radius01 x : ℂ) / (radius3 x : ℂ)) (x 2 / (radius3 x : ℂ))

private theorem plane01_mem_unitary (x : Vec3) : plane01 x ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  by_cases h : radius01 x = 0
  · simp [plane01, h]
  · simp only [plane01, ite_eq_right h]
    exact givens01_mem_unitary _ _ (pair_normalized _ _ h)

private theorem plane02_mem_unitary (x : Vec3) (hx : radius3 x ≠ 0) :
    plane02 x ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply givens02_mem_unitary
  have h : pairRadius (radius01 x : ℂ) (x 2) ≠ 0 := by rwa [pairRadius_radius01]
  simpa only [pairRadius_radius01] using pair_normalized _ _ h

/-- A unitary extension of the normalized vector, with the identity at the zero vector.
The two Givens rotations act in planes 0–2 and 0–1, respectively. -/
def frame (x : Vec3) : Matrix.unitaryGroup (Fin 3) ℂ := by
  classical
  exact if h : radius3 x = 0 then 1 else
    ⟨plane01 x * plane02 x, (Matrix.unitaryGroup (Fin 3) ℂ).mul_mem
      (plane01_mem_unitary x) (plane02_mem_unitary x h)⟩

theorem frame_first_column (x : Vec3) (hx : radius3 x ≠ 0) (i : Fin 3) :
    (frame x).val i 0 = x i / (radius3 x : ℂ) := by
  unfold frame
  rw [dite_eq_right hx]
  change (plane01 x * plane02 x) i 0 = _
  by_cases h : radius01 x = 0
  · have hz : x 0 = 0 ∧ x 1 = 0 := (pairRadius_eq_zero_iff _ _).mp h
    fin_cases i <;> simp [plane01, plane02, givens02, h, hz.1, hz.2]
  · have hs : (radius01 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    fin_cases i <;> simp [plane01, plane02, givens01, givens02, h, Matrix.mul_apply,
      Fin.sum_univ_three] <;> field_simp

@[fun_prop]
theorem continuous_radius3 : Continuous radius3 := by
  unfold radius3
  fun_prop

@[fun_prop]
private theorem continuous_radius01 : Continuous radius01 := by
  unfold radius01 pairRadius
  fun_prop

private theorem measurable_plane01_entry (i j : Fin 3) :
    Measurable (fun x => plane01 x i j) := by
  have hs : MeasurableSet {x : Vec3 | radius01 x = 0} :=
    measurableSet_eq_fun continuous_radius01.measurable measurable_const
  have hfun : (fun x => plane01 x i j) =
      fun x => if radius01 x = 0 then (1 : Mat3) i j
        else givens01 (x 0 / (radius01 x : ℂ)) (x 1 / (radius01 x : ℂ)) i j := by
    funext x
    by_cases h : radius01 x = 0 <;> simp [plane01, h]
  rw [hfun]
  apply Measurable.ite hs measurable_const
  fin_cases i <;> fin_cases j <;> simp [givens01] <;> fun_prop

private theorem measurable_plane02_entry (i j : Fin 3) :
    Measurable (fun x => plane02 x i j) := by
  fin_cases i <;> fin_cases j <;> simp [plane02, givens02] <;> fun_prop

private theorem measurable_product_entry (i j : Fin 3) :
    Measurable (fun x => (plane01 x * plane02 x) i j) := by
  convert
    (((measurable_plane01_entry i 0).mul (measurable_plane02_entry 0 j)).add
      ((measurable_plane01_entry i 1).mul (measurable_plane02_entry 1 j))).add
        ((measurable_plane01_entry i 2).mul (measurable_plane02_entry 2 j)) using 1
  funext x
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Pi.add_apply, Pi.mul_apply]

theorem measurable_frame : Measurable frame := by
  have hm : Measurable (fun x => (frame x).val) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have hs : MeasurableSet {x : Vec3 | radius3 x = 0} :=
      measurableSet_eq_fun continuous_radius3.measurable measurable_const
    have hfun : (fun x => (frame x).val i j) =
        fun x => if radius3 x = 0 then (1 : Mat3) i j else (plane01 x * plane02 x) i j := by
      funext x
      by_cases h : radius3 x = 0 <;> simp [frame, h]
    rw [hfun]
    exact Measurable.ite hs measurable_const (measurable_product_entry i j)
  exact hm.subtype_mk

end

end HookRH.QR3
