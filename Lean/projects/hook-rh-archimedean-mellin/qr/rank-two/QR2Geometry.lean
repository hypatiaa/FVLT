import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

open scoped Matrix

namespace HookRH.QR2

noncomputable section

abbrev Vec := Fin 2 → ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def radius (x : Vec) : ℝ := Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)

def first (x : Vec) : Vec := fun i => x i / (radius x : ℂ)

def companion (x : Vec) : Vec :=
  ![-(starRingEnd ℂ (x 1)) / (radius x : ℂ), starRingEnd ℂ (x 0) / (radius x : ℂ)]

def inner (x y : Vec) : ℂ :=
  starRingEnd ℂ (x 0) * y 0 + starRingEnd ℂ (x 1) * y 1

def upper (x y : Vec) : ℂ := inner (first x) y

def residual (x y : Vec) : ℂ := inner (companion x) y

def second (x y : Vec) : Vec :=
  fun i => companion x i * (residual x y / (‖residual x y‖ : ℂ))

def columns (x y : Vec) : Mat := !![x 0, y 0; x 1, y 1]

def qFactor (x y : Vec) : Mat := columns (first x) (second x y)

def rFactor (x y : Vec) : Mat :=
  !![(radius x : ℂ), upper x y; 0, (‖residual x y‖ : ℂ)]

theorem radius_nonneg (x : Vec) : 0 ≤ radius x := Real.sqrt_nonneg _

private theorem radius_sq_complex (x : Vec) :
    (radius x : ℂ) ^ 2 =
      starRingEnd ℂ (x 0) * x 0 + starRingEnd ℂ (x 1) * x 1 := by
  rw [Complex.conj_mul', Complex.conj_mul']
  have h : radius x ^ (2 : ℕ) = ‖x 0‖ ^ (2 : ℕ) + ‖x 1‖ ^ (2 : ℕ) :=
    Real.sq_sqrt (by positivity)
  exact_mod_cast h

theorem inner_first_self (x : Vec) (hx : radius x ≠ 0) : inner (first x) (first x) = 1 := by
  have hr : (radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  simp only [inner, first, map_div₀, Complex.conj_ofReal]
  field_simp
  rw [← radius_sq_complex]

theorem inner_companion_self (x : Vec) (hx : radius x ≠ 0) :
    inner (companion x) (companion x) = 1 := by
  have hr : (radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  simp [inner, companion, map_div₀]
  field_simp
  rw [radius_sq_complex]
  ring

theorem inner_first_companion (x : Vec) : inner (first x) (companion x) = 0 := by
  simp [inner, first, companion, map_div₀]
  ring

theorem inner_conj (x y : Vec) : starRingEnd ℂ (inner x y) = inner y x := by
  simp [inner]
  ring

theorem inner_smul_right (x y : Vec) (c : ℂ) :
    inner x (fun i => y i * c) = inner x y * c := by
  unfold inner
  ring

theorem inner_companion_first (x : Vec) : inner (companion x) (first x) = 0 := by
  rw [← inner_conj, inner_first_companion, map_zero]

/-- The normalized first column and its canonical companion span a unitary frame. -/
theorem columns_first_companion_mem_unitaryGroup (x : Vec) (hx : radius x ≠ 0) :
    columns (first x) (companion x) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [columns, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, inner]
      using inner_first_self x hx
  · simpa [columns, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, inner]
      using inner_first_companion x
  · simpa [columns, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, inner]
      using inner_companion_first x
  · simpa [columns, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, inner]
      using inner_companion_self x hx

theorem companion_adjoint_mulVec_zero (x y : Vec) :
    ((columns (first x) (companion x))ᴴ *ᵥ y) 0 = upper x y := by
  simp [columns, Matrix.mulVec, dotProduct, Fin.sum_univ_two, upper, inner]

theorem companion_adjoint_mulVec_one (x y : Vec) :
    ((columns (first x) (companion x))ᴴ *ᵥ y) 1 = residual x y := by
  simp [columns, Matrix.mulVec, dotProduct, Fin.sum_univ_two, residual, inner]

private theorem inner_second_self (x y : Vec) (hx : radius x ≠ 0)
    (hw : residual x y ≠ 0) : inner (second x y) (second x y) = 1 := by
  let z := residual x y / (‖residual x y‖ : ℂ)
  change inner (fun i => companion x i * z) (fun i => companion x i * z) = 1
  rw [inner_smul_right, ← inner_conj, inner_smul_right, inner_companion_self x hx,
    one_mul, map_div₀, Complex.conj_ofReal]
  have hr : (‖residual x y‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  change (starRingEnd ℂ (residual x y) / (‖residual x y‖ : ℂ)) *
    (residual x y / (‖residual x y‖ : ℂ)) = 1
  rw [← mul_div_mul_comm, Complex.conj_mul', ← pow_two, div_self (pow_ne_zero 2 hr)]

private theorem inner_first_second (x y : Vec) : inner (first x) (second x y) = 0 := by
  unfold second
  rw [inner_smul_right, inner_first_companion, zero_mul]

theorem qFactor_conjTranspose_mul (x y : Vec) (hx : radius x ≠ 0)
    (hw : residual x y ≠ 0) : (qFactor x y)ᴴ * qFactor x y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [qFactor, columns, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, inner]
      using inner_first_self x hx
  · simpa [qFactor, columns, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, inner]
      using inner_first_second x y
  · have h : inner (second x y) (first x) = 0 := by
      rw [← inner_conj, inner_first_second, map_zero]
    simpa [qFactor, columns, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, inner] using h
  · simpa [qFactor, columns, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, inner]
      using inner_second_self x y hx hw

theorem basis_decomposition (x y : Vec) (hx : radius x ≠ 0) (i : Fin 2) :
    first x i * upper x y + companion x i * residual x y = y i := by
  have hr : (radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  fin_cases i <;> simp [upper, residual, inner, first, companion, map_div₀] <;>
    field_simp <;> rw [radius_sq_complex] <;> ring

theorem qFactor_mul_rFactor (x y : Vec) (hx : radius x ≠ 0)
    (hw : residual x y ≠ 0) : qFactor x y * rFactor x y = columns x y := by
  have hr : (radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hs : (‖residual x y‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have hsecond (i : Fin 2) :
      second x y i * (‖residual x y‖ : ℂ) = companion x i * residual x y := by
    simp [second, mul_assoc, div_mul_cancel₀ _ hs]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [qFactor, rFactor, columns, Matrix.mul_apply, Fin.sum_univ_two, first,
      div_mul_cancel₀ _ hr]
  · simpa [qFactor, rFactor, columns, Matrix.mul_apply, Fin.sum_univ_two, hsecond]
      using basis_decomposition x y hx 0
  · simp [qFactor, rFactor, columns, Matrix.mul_apply, Fin.sum_univ_two, first,
      div_mul_cancel₀ _ hr]
  · simpa [qFactor, rFactor, columns, Matrix.mul_apply, Fin.sum_univ_two, hsecond]
      using basis_decomposition x y hx 1

@[fun_prop]
theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

@[fun_prop]
theorem measurable_first_coord (i : Fin 2) : Measurable (fun x : Vec => first x i) := by
  unfold first
  fun_prop

@[fun_prop]
theorem measurable_companion_coord (i : Fin 2) :
    Measurable (fun x : Vec => companion x i) := by
  fin_cases i <;> simp [companion] <;> fun_prop

@[fun_prop]
theorem measurable_inner : Measurable (fun p : Vec × Vec => inner p.1 p.2) := by
  unfold inner
  fun_prop

@[fun_prop]
theorem measurable_first : Measurable first := Measurable.of_eval measurable_first_coord

@[fun_prop]
theorem measurable_companion : Measurable companion :=
  Measurable.of_eval measurable_companion_coord

@[fun_prop]
theorem measurable_upper : Measurable (fun p : Vec × Vec => upper p.1 p.2) := by
  unfold upper
  exact measurable_inner.comp ((measurable_first.comp measurable_fst).prodMk measurable_snd)

@[fun_prop]
theorem measurable_residual : Measurable (fun p : Vec × Vec => residual p.1 p.2) := by
  unfold residual
  exact measurable_inner.comp ((measurable_companion.comp measurable_fst).prodMk measurable_snd)

@[fun_prop]
theorem measurable_second_coord (i : Fin 2) :
    Measurable (fun p : Vec × Vec => second p.1 p.2 i) := by
  unfold second
  fun_prop

theorem measurable_qFactor_entries (i j : Fin 2) :
    Measurable (fun p : Vec × Vec => qFactor p.1 p.2 i j) := by
  fin_cases i <;> fin_cases j <;> simp [qFactor, columns] <;> fun_prop

theorem measurable_rFactor_entries (i j : Fin 2) :
    Measurable (fun p : Vec × Vec => rFactor p.1 p.2 i j) := by
  fin_cases i <;> fin_cases j <;> simp [rFactor] <;> fun_prop

theorem measurable_qFactor : Measurable (fun p : Vec × Vec => qFactor p.1 p.2) :=
  Measurable.of_eval fun i => Measurable.of_eval (measurable_qFactor_entries i)

theorem measurable_rFactor : Measurable (fun p : Vec × Vec => rFactor p.1 p.2) :=
  Measurable.of_eval fun i => Measurable.of_eval (measurable_rFactor_entries i)

theorem qFactor_mem_unitaryGroup (x y : Vec) (hx : radius x ≠ 0) (hw : residual x y ≠ 0) :
    qFactor x y ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (qFactor_conjTranspose_mul x y hx hw)

theorem measurableSet_regular :
    MeasurableSet {p : Vec × Vec | radius p.1 ≠ 0 ∧ residual p.1 p.2 ≠ 0} :=
  (measurableSet_eq_fun (continuous_radius.measurable.comp measurable_fst)
    measurable_const).compl.inter (measurableSet_eq_fun measurable_residual measurable_const).compl

/-- Unit-valued QR map on every input, using the identity where a QR pivot vanishes. -/
def unitaryFactor (p : Vec × Vec) : Matrix.unitaryGroup (Fin 2) ℂ := by
  classical
  exact if h : radius p.1 ≠ 0 ∧ residual p.1 p.2 ≠ 0
    then ⟨qFactor p.1 p.2, qFactor_mem_unitaryGroup p.1 p.2 h.1 h.2⟩ else 1

theorem unitaryFactor_val_of_regular (x y : Vec) (hx : radius x ≠ 0) (hw : residual x y ≠ 0) :
    (unitaryFactor (x, y)).val = qFactor x y := by
  unfold unitaryFactor
  rw [dite_eq_left (And.intro hx hw)]

theorem measurable_unitaryFactor :
    Measurable ((Subtype.val : Matrix.unitaryGroup (Fin 2) ℂ → Mat) ∘ unitaryFactor) := by
  classical
  let s : Set (Vec × Vec) := {p | radius p.1 ≠ 0 ∧ residual p.1 p.2 ≠ 0}
  have hval : (Subtype.val : Matrix.unitaryGroup (Fin 2) ℂ → Mat) ∘ unitaryFactor =
      s.piecewise (fun p => qFactor p.1 p.2) (fun _ => 1) := by
    funext p
    by_cases hp : radius p.1 ≠ 0 ∧ residual p.1 p.2 ≠ 0
    · simp [s, unitaryFactor, Set.piecewise, hp]
    · simp [s, unitaryFactor, Set.piecewise, hp]
  rw [hval]
  exact measurable_qFactor.piecewise measurableSet_regular measurable_const

theorem measurable_unitaryFactor_subtype : Measurable unitaryFactor :=
  measurable_unitaryFactor.subtype_mk

theorem columns_mulVec (U : Mat) (x y : Vec) :
    columns (U *ᵥ x) (U *ᵥ y) = U * columns x y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [columns, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

theorem inner_mulVec_unitary (U : Mat) (hU : Uᴴ * U = 1) (x y : Vec) :
    inner (U *ᵥ x) (U *ᵥ y) = inner x y := by
  have hGram :
      (columns (U *ᵥ x) (U *ᵥ y))ᴴ * columns (U *ᵥ x) (U *ᵥ y) =
        (columns x y)ᴴ * columns x y := by
    rw [columns_mulVec, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have h := congrArg (fun A : Mat => A 0 1) hGram
  simpa [inner, columns, Matrix.mul_apply, Fin.sum_univ_two] using h

theorem radius_mulVec_unitary (U : Mat) (hU : Uᴴ * U = 1) (x : Vec) :
    radius (U *ᵥ x) = radius x := by
  have h := inner_mulVec_unitary U hU x x
  unfold inner at h
  rw [← radius_sq_complex, ← radius_sq_complex] at h
  apply (sq_eq_sq₀ (radius_nonneg _) (radius_nonneg _)).mp
  exact_mod_cast h

theorem first_mulVec_unitary (U : Mat) (hU : Uᴴ * U = 1) (x : Vec) :
    first (U *ᵥ x) = U *ᵥ first x := by
  ext i
  simp [first, radius_mulVec_unitary U hU, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, add_div, mul_div_assoc]

theorem upper_mulVec_unitary (U : Mat) (hU : Uᴴ * U = 1) (x y : Vec) :
    upper (U *ᵥ x) (U *ᵥ y) = upper x y := by
  unfold upper
  rw [first_mulVec_unitary U hU, inner_mulVec_unitary U hU]

private theorem inner_add_left (x y z : Vec) :
    inner (fun i => x i + y i) z = inner x z + inner y z := by
  simp only [inner, map_add]
  ring

private theorem inner_smul_left (x y : Vec) (c : ℂ) :
    inner (fun i => x i * c) y = inner x y * starRingEnd ℂ c := by
  simp only [inner, map_mul]
  ring

theorem inner_self_decomposition (x y : Vec) (hx : radius x ≠ 0) :
    inner y y = (‖upper x y‖ : ℂ) ^ 2 + (‖residual x y‖ : ℂ) ^ 2 := by
  let z := upper x y
  let w := residual x y
  have hdec : (fun i => first x i * z + companion x i * w) = y :=
    funext (basis_decomposition x y hx)
  calc
    inner y y = inner (fun i => first x i * z + companion x i * w) y := by rw [hdec]
    _ = (‖z‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      change z * starRingEnd ℂ z + w * starRingEnd ℂ w = _
      rw [Complex.mul_conj', Complex.mul_conj']

theorem residual_norm_mulVec_unitary (U : Mat) (hU : Uᴴ * U = 1)
    (x y : Vec) (hx : radius x ≠ 0) :
    ‖residual (U *ᵥ x) (U *ᵥ y)‖ = ‖residual x y‖ := by
  have h := inner_mulVec_unitary U hU y y
  have hx' : radius (U *ᵥ x) ≠ 0 := by rwa [radius_mulVec_unitary U hU]
  rw [inner_self_decomposition _ _ hx', inner_self_decomposition _ _ hx,
    upper_mulVec_unitary U hU] at h
  have hs := add_left_cancel h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact_mod_cast hs

private theorem second_eq_normalized_remainder (x y : Vec) (hx : radius x ≠ 0) (i : Fin 2) :
    second x y i = (y i - first x i * upper x y) / (‖residual x y‖ : ℂ) := by
  have h := basis_decomposition x y hx i
  unfold second
  rw [← h]
  simp [mul_div_assoc]

theorem second_mulVec_unitary (U : Mat) (hU : Uᴴ * U = 1)
    (x y : Vec) (hx : radius x ≠ 0) :
    second (U *ᵥ x) (U *ᵥ y) = U *ᵥ second x y := by
  have hx' : radius (U *ᵥ x) ≠ 0 := by rwa [radius_mulVec_unitary U hU]
  ext i
  simp [second_eq_normalized_remainder _ _ hx', second_eq_normalized_remainder _ _ hx,
    first_mulVec_unitary U hU, upper_mulVec_unitary U hU, residual_norm_mulVec_unitary U hU _ _ hx,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem qFactor_mulVec_unitary (U : Mat) (hU : Uᴴ * U = 1)
    (x y : Vec) (hx : radius x ≠ 0) :
    qFactor (U *ᵥ x) (U *ᵥ y) = U * qFactor x y := by
  unfold qFactor
  rw [first_mulVec_unitary U hU, second_mulVec_unitary U hU _ _ hx, columns_mulVec]

theorem rFactor_mulVec_unitary (U : Mat) (hU : Uᴴ * U = 1)
    (x y : Vec) (hx : radius x ≠ 0) :
    rFactor (U *ᵥ x) (U *ᵥ y) = rFactor x y := by
  simp only [rFactor, radius_mulVec_unitary U hU, upper_mulVec_unitary U hU,
    residual_norm_mulVec_unitary U hU _ _ hx]

theorem unitaryFactor_mulVec_unitary (U : Matrix.unitaryGroup (Fin 2) ℂ) (x y : Vec)
    (hx : radius x ≠ 0) (hw : residual x y ≠ 0) :
    unitaryFactor (U.val *ᵥ x, U.val *ᵥ y) = U * unitaryFactor (x, y) := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hx' : radius (U.val *ᵥ x) ≠ 0 := by rwa [radius_mulVec_unitary U.val hU]
  have hw' : residual (U.val *ᵥ x) (U.val *ᵥ y) ≠ 0 := by
    rw [← norm_ne_zero_iff, residual_norm_mulVec_unitary U.val hU _ _ hx]
    exact norm_ne_zero_iff.mpr hw
  apply Subtype.ext
  change (unitaryFactor (U.val *ᵥ x, U.val *ᵥ y)).val = U.val * (unitaryFactor (x, y)).val
  rw [unitaryFactor_val_of_regular _ _ hx' hw', unitaryFactor_val_of_regular _ _ hx hw,
    qFactor_mulVec_unitary U.val hU _ _ hx]

end

end HookRH.QR2
