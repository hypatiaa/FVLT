import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.UnitaryGroup

namespace HookRH.QR

open Matrix

private theorem isUnit_det_of_positive_diagonal {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.IsUpperTriangular)
    (hpos : ∀ i, ∃ r : ℝ, 0 < r ∧ R i i = (r : ℂ)) : IsUnit R.det := by
  rw [det_of_isUpperTriangular hR]
  apply isUnit_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  obtain ⟨r, hr, hri⟩ := hpos i
  rw [hri]
  exact Complex.ofReal_ne_zero.mpr hr.ne'

private theorem transition_mul {n : ℕ} {Q Q' R R' : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ) (hprod : Q * R = Q' * R') :
    (star Q * Q') * R' = R := by
  rw [Matrix.mul_assoc, ← hprod, ← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp hQ,
    one_mul]

private theorem transition_upper {n : ℕ} {Q Q' R R' : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ) (hprod : Q * R = Q' * R')
    (hR : R.IsUpperTriangular) (hR' : R'.IsUpperTriangular) [Invertible R'] :
    (star Q * Q').IsUpperTriangular := by
  have h : star Q * Q' = R * R'⁻¹ := by
    rw [← transition_mul hQ hprod, Matrix.mul_assoc, mul_inv_of_invertible, mul_one]
  rw [h]
  exact hR.mul (blockTriangular_inv_of_blockTriangular hR')

/-- For a fixed product, a unitary left factor and an upper triangular right factor
with strictly positive real diagonal entries are unique. -/
theorem positive_qr_unique {n : ℕ} {Q Q' R R' : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ) (hQ' : Q' ∈ unitaryGroup (Fin n) ℂ)
    (hR : R.IsUpperTriangular) (hR' : R'.IsUpperTriangular)
    (hpos : ∀ i, ∃ r : ℝ, 0 < r ∧ R i i = (r : ℂ))
    (hpos' : ∀ i, ∃ r : ℝ, 0 < r ∧ R' i i = (r : ℂ))
    (hprod : Q * R = Q' * R') : Q = Q' ∧ R = R' := by
  classical
  have hIsUnit := R.isUnit_iff_isUnit_det.mpr (isUnit_det_of_positive_diagonal hR hpos)
  have hIsUnit' := R'.isUnit_iff_isUnit_det.mpr (isUnit_det_of_positive_diagonal hR' hpos')
  obtain ⟨hi⟩ := hIsUnit.nonempty_invertible
  obtain ⟨hi'⟩ := hIsUnit'.nonempty_invertible
  let : Invertible R := hi
  let : Invertible R' := hi'
  let U := star Q * Q'
  have hUR : U * R' = R := transition_mul hQ hprod
  have hUpper : U.IsUpperTriangular := transition_upper hQ hprod hR hR'
  have hLower : (star U).IsUpperTriangular := by
    simpa only [U, star_mul, star_star] using transition_upper hQ' hprod.symm hR' hR
  have hOff : ∀ i j, i ≠ j → U i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hz : (star U) j i = 0 := hLower hlt
      change star (U i j) = 0 at hz
      simpa using congrArg star hz
    · exact hUpper hgt
  have hU : U ∈ unitaryGroup (Fin n) ℂ := by
    apply mem_unitaryGroup_iff.mpr
    dsimp [U]
    rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc Q',
      mem_unitaryGroup_iff.mp hQ', one_mul, mem_unitaryGroup_iff'.mp hQ]
  have hRow (S : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
      (U * S) i j = U i i * S i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hki
      rw [hOff i k hki.symm, zero_mul]
    · simp
  have hDiag (i : Fin n) : U i i = 1 := by
    obtain ⟨r, hr, hri⟩ := hpos i
    obtain ⟨s, hs, hsi⟩ := hpos' i
    have hd : U i i * (s : ℂ) = (r : ℂ) := by
      have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i) hUR
      simpa only [hRow, hsi, hri] using he
    have hu₀ := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i)
      (mem_unitaryGroup_iff.mp hU)
    change (U * star U) i i = (1 : Matrix (Fin n) (Fin n) ℂ) i i at hu₀
    rw [hRow, Matrix.one_apply_eq] at hu₀
    change U i i * star (U i i) = 1 at hu₀
    have hn := congrArg norm hu₀
    simp only [norm_mul, norm_star, norm_one] at hn
    have hm : ‖U i i‖ = 1 := by
      nlinarith [norm_nonneg (U i i)]
    have hrs := congrArg norm hd
    simp only [norm_mul, hm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_pos hs] at hrs
    rw [← hrs] at hd
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') (by simpa using hd)
  have hOne : U = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.one_apply_eq] using hDiag i
    · rw [hOff i j hij, Matrix.one_apply_ne hij]
  have hQeq := congrArg (fun A => Q * A) hOne
  change Q * (star Q * Q') = Q * 1 at hQeq
  rw [← Matrix.mul_assoc, mem_unitaryGroup_iff.mp hQ, one_mul, mul_one] at hQeq
  exact ⟨hQeq.symm, by simpa [hOne] using hUR.symm⟩

end HookRH.QR
