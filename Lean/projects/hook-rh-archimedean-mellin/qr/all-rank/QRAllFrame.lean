import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

open scoped BigOperators Matrix

namespace HookRH.QRAll

noncomputable section

abbrev Vec (n : ℕ) := Fin (n + 1) → ℂ
abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

variable {n : ℕ}

/-- Euclidean length in the finite coordinate representation. -/
def radius (x : Vec n) : ℝ := Real.sqrt (∑ i, ‖x i‖ ^ 2)

def normalized (x : Vec n) : Vec n := fun i => x i / (radius x : ℂ)

theorem radius_nonneg (x : Vec n) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem radius_sq (x : Vec n) : radius x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem radius_eq_zero_iff (x : Vec n) : radius x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hs := radius_sq x
    rw [hx, zero_pow (by decide), eq_comm] at hs
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs
    funext i
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp (hi i (Finset.mem_univ i)))
  · rintro rfl
    simp [radius]

@[fun_prop]
theorem continuous_radius : Continuous (@radius n) := by
  unfold radius
  fun_prop

@[fun_prop]
theorem measurable_normalized_coord (i : Fin (n + 1)) :
    Measurable (fun x : Vec n => normalized x i) := by
  unfold normalized
  fun_prop

private def basis0 : Vec n := Pi.single 0 1

private def denominator (u : Vec n) : ℂ := 1 - star (u 0)

private def difference (u : Vec n) : Vec n := basis0 - u

private def outer (u : Vec n) : Mat n :=
  Matrix.vecMulVec (difference u) (star (difference u))

private def householder (u : Vec n) : Mat n := 1 - (denominator u)⁻¹ • outer u

private theorem normalized_dot (x : Vec n) (hx : radius x ≠ 0) :
    star (normalized x) ⬝ᵥ normalized x = 1 := by
  have hr : (radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hconj (z : ℂ) : star (z / (radius x : ℂ)) = star z / (radius x : ℂ) := by
    change starRingEnd ℂ (z / (radius x : ℂ)) = star z / (radius x : ℂ)
    rw [map_div₀, Complex.conj_ofReal]
    rfl
  have hn (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := Complex.conj_mul' z
  calc
    star (normalized x) ⬝ᵥ normalized x =
        ∑ i, (‖x i‖ : ℂ) ^ 2 / (radius x : ℂ) ^ 2 := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      change star (x i / (radius x : ℂ)) * (x i / (radius x : ℂ)) = _
      rw [hconj, ← mul_div_mul_comm, hn, pow_two (radius x : ℂ)]
    _ = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      have h : (∑ i, (‖x i‖ : ℂ) ^ 2) = (radius x : ℂ) ^ 2 := by
        exact_mod_cast (radius_sq x).symm
      rw [h, mul_inv_cancel₀ (pow_ne_zero 2 hr)]

private theorem basis0_of_denom_zero (u : Vec n)
    (hu : star u ⬝ᵥ u = 1) (hd : denominator u = 0) : u = basis0 := by
  have hzero : u 0 = 1 := by
    have h := (sub_eq_zero.mp hd).symm
    simpa using congrArg star h
  have hnorm (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := Complex.conj_mul' z
  have hs : (∑ i, (‖u i‖ : ℂ) ^ 2) = 1 := by
    simpa only [dotProduct, Pi.star_apply, hnorm] using hu
  have hs' : (∑ i, ‖u i‖ ^ (2 : ℕ)) = 1 := by exact_mod_cast hs
  rw [Fin.sum_univ_succ, hzero, norm_one, one_pow, add_eq_left] at hs'
  have htail := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs'
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [basis0] using hzero
  · simpa [basis0] using
      (norm_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp (htail j (Finset.mem_univ j))) :
        u j.succ = 0)

private theorem one_first_column (i : Fin (n + 1)) : (1 : Mat n) i 0 = basis0 i := by
  by_cases hi : i = 0 <;> simp [Matrix.one_apply, basis0, hi]

private theorem householder_first_column (u : Vec n) (hd : denominator u ≠ 0)
    (i : Fin (n + 1)) : householder u i 0 = u i := by
  have hz : star (difference u 0) = denominator u := by
    simp [difference, basis0, denominator]
  simp only [householder, outer, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.star_apply, one_first_column, hz]
  rw [← mul_assoc, mul_comm (denominator u)⁻¹, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  simp [difference]

private theorem outer_conjTranspose (u : Vec n) : (outer u)ᴴ = outer u := by
  simp [outer, Matrix.conjTranspose_vecMulVec]

private theorem outer_sq (u : Vec n) (hu : star u ⬝ᵥ u = 1) :
    outer u * outer u = (denominator u + star (denominator u)) • outer u := by
  have hb : (star (basis0 : Vec n)) = basis0 := by
    funext i
    by_cases hi : i = 0 <;> simp [basis0, hi]
  have hdot : star (difference u) ⬝ᵥ difference u = denominator u + star (denominator u) := by
    simp only [difference, star_sub, hb, sub_dotProduct, dotProduct_sub, hu]
    simp only [basis0, single_one_dotProduct, dotProduct_single_one, Pi.single_eq_same,
      Pi.star_apply, denominator, star_sub, star_one, star_star]
    ring
  unfold outer
  rw [Matrix.vecMulVec_mul_vecMulVec, hdot, Matrix.vecMulVec_smul]

private theorem householder_mem_unitary (u : Vec n) (hu : star u ⬝ᵥ u = 1)
    (hd : denominator u ≠ 0) : householder u ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (householder u)ᴴ * householder u = 1
  have hs : star (denominator u) ≠ 0 := fun h => hd (star_eq_zero.mp h)
  unfold householder
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    outer_conjTranspose, star_inv₀, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, outer_sq u hu, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Measurable unitary extension of the normalized first column.
The zero vector and vectors already pointing along the first basis vector use the identity. -/
def frame (x : Vec n) : Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  classical
  exact if h : radius x ≠ 0 ∧ denominator (normalized x) ≠ 0 then
    ⟨householder (normalized x), householder_mem_unitary _ (normalized_dot x h.1) h.2⟩ else 1

theorem frame_first_column (x : Vec n) (hx : radius x ≠ 0) (i : Fin (n + 1)) :
    (frame x).val i 0 = normalized x i := by
  by_cases hd : denominator (normalized x) = 0
  · have hu := basis0_of_denom_zero (normalized x) (normalized_dot x hx) hd
    unfold frame
    rw [dite_eq_right (fun h => h.2 hd), hu]
    exact one_first_column i
  · unfold frame
    rw [dite_eq_left (And.intro hx hd)]
    exact householder_first_column _ hd i

@[fun_prop]
private theorem measurable_denom : Measurable (fun x : Vec n => denominator (normalized x)) := by
  unfold denominator
  fun_prop

private theorem measurable_householder_entry (i j : Fin (n + 1)) :
    Measurable (fun x : Vec n => householder (normalized x) i j) := by
  simp only [householder, outer, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.star_apply, difference, Pi.sub_apply]
  fun_prop

theorem measurable_frame : Measurable (@frame n) := by
  classical
  have hm : Measurable (fun x : Vec n => (frame x).val) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have hs : MeasurableSet {x : Vec n | radius x ≠ 0 ∧ denominator (normalized x) ≠ 0} :=
      (measurableSet_eq_fun continuous_radius.measurable measurable_const).compl.inter
        (measurableSet_eq_fun measurable_denom measurable_const).compl
    have hfun : (fun x : Vec n => (frame x).val i j) =
        fun x => if radius x ≠ 0 ∧ denominator (normalized x) ≠ 0 then
          householder (normalized x) i j else (1 : Mat n) i j := by
      funext x
      by_cases h : radius x ≠ 0 ∧ denominator (normalized x) ≠ 0 <;> simp [frame, h]
    rw [hfun]
    exact Measurable.ite hs (measurable_householder_entry i j) measurable_const
  exact hm.subtype_mk

end

end HookRH.QRAll
