import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

namespace HookRH.QR

open scoped Matrix

local notation "Mat" => fun n : ℕ => Matrix (Fin n) (Fin n) ℂ
local notation "Unitary" => fun n : ℕ => Matrix.unitaryGroup (Fin n) ℂ

/-- Assemble a square matrix from its first diagonal entry, its top row after that
entry, and its lower-right block. Its first column is zero below the diagonal. -/
def headBlock {n : ℕ} (r : ℂ) (row : Fin n → ℂ) (S : Mat n) : Mat (n + 1) :=
  fun i j => Fin.cases (Fin.cases r row j) (fun i' => Fin.cases 0 (S i') j) i

@[simp] theorem headBlock_zero_zero {n : ℕ} (r : ℂ) (row : Fin n → ℂ) (S : Mat n) :
    headBlock r row S 0 0 = r := rfl

@[simp] theorem headBlock_zero_succ {n : ℕ} (r : ℂ) (row : Fin n → ℂ) (S : Mat n)
    (j : Fin n) : headBlock r row S 0 j.succ = row j := rfl

@[simp] theorem headBlock_succ_zero {n : ℕ} (r : ℂ) (row : Fin n → ℂ) (S : Mat n)
    (i : Fin n) : headBlock r row S i.succ 0 = 0 := rfl

@[simp] theorem headBlock_succ_succ {n : ℕ} (r : ℂ) (row : Fin n → ℂ) (S : Mat n)
    (i j : Fin n) : headBlock r row S i.succ j.succ = S i j := rfl

private theorem liftBlock_star {n : ℕ} (Q : Mat n) :
    (headBlock 1 0 Q)ᴴ = headBlock 1 0 Qᴴ := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Matrix.conjTranspose_apply]

theorem liftBlock_mul {n : ℕ} (Q : Mat n) (r : ℂ) (row : Fin n → ℂ) (S : Mat n) :
    headBlock 1 0 Q * headBlock r row S = headBlock r row (Q * S) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem headBlock_one {n : ℕ} :
    headBlock 1 0 (1 : Mat n) = (1 : Mat (n + 1)) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

/-- Embed the unitary group by fixing the first basis vector. -/
def liftUnitary {n : ℕ} (Q : Unitary n) : Unitary (n + 1) :=
  ⟨headBlock 1 0 Q.val, Matrix.mem_unitaryGroup_iff'.mpr <| by
    have hQ := Matrix.mem_unitaryGroup_iff'.mp Q.property
    change Q.valᴴ * Q.val = 1 at hQ
    change (headBlock 1 0 Q.val)ᴴ * headBlock 1 0 Q.val = 1
    rw [liftBlock_star, liftBlock_mul, hQ, headBlock_one]⟩

theorem liftUnitary_mul_headBlock {n : ℕ} (Q : Unitary n) (r : ℂ)
    (row : Fin n → ℂ) (S : Mat n) :
    (liftUnitary Q).val * headBlock r row S = headBlock r row (Q.val * S) :=
  liftBlock_mul Q.val r row S

theorem headBlock_measurable {n : ℕ} {α : Type*} [MeasurableSpace α]
    {r : α → ℂ} {row : α → Fin n → ℂ} {S : α → Mat n}
    (hr : Measurable r) (hrow : Measurable row) (hS : Measurable S) :
    Measurable (fun x => headBlock (r x) (row x) (S x)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp only [
    headBlock_zero_zero, headBlock_zero_succ, headBlock_succ_zero, headBlock_succ_succ]
  · exact hr
  · exact (measurable_pi_apply _).comp hrow
  · exact measurable_const
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hS)

theorem liftUnitary_measurable {n : ℕ} :
    Measurable (@liftUnitary n) := by
  apply Measurable.subtype_mk
  exact headBlock_measurable measurable_const measurable_const measurable_subtype_coe

theorem headBlock_isUpper {n : ℕ} {S : Mat n} (hS : S.IsUpperTriangular)
    (r : ℂ) (row : Fin n → ℂ) : (headBlock r row S).IsUpperTriangular := by
  intro i j
  change j < i → headBlock r row S i j = 0
  induction i using Fin.cases <;> induction j using Fin.cases
  · simp
  · simp
  · simp
  · intro hij
    exact hS (Fin.succ_lt_succ_iff.mp hij)

theorem headBlock_diag_pos {n : ℕ} {r : ℝ} {S : Mat n} (hr : 0 < r)
    (row : Fin n → ℂ) (hS : ∀ i, ∃ s : ℝ, 0 < s ∧ S i i = (s : ℂ)) (i : Fin (n + 1)) :
    ∃ s : ℝ, 0 < s ∧ headBlock (r : ℂ) row S i i = (s : ℂ) := by
  induction i using Fin.cases with
  | zero => exact ⟨r, hr, rfl⟩
  | succ i => exact hS i

/-- The lower-right block after deleting the first row and column. -/
def tailBlock {n : ℕ} (M : Mat (n + 1)) : Mat n := M.submatrix Fin.succ Fin.succ

theorem tailBlock_measurable {n : ℕ} : Measurable (@tailBlock n) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply j.succ).comp (measurable_pi_apply i.succ)

/-- A unitary frame with first column proportional to the input first column
rotates the input into upper block form. -/
theorem star_mul_eq_headBlock {n : ℕ} (U : Unitary (n + 1)) (M : Mat (n + 1)) (r : ℂ)
    (hM : ∀ i, M i 0 = U.val i 0 * r) :
    U.valᴴ * M = headBlock r (fun j => (U.valᴴ * M) 0 j.succ)
      (tailBlock (U.valᴴ * M)) := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.property
  change U.valᴴ * U.val = 1 at hU
  have hcol (i : Fin (n + 1)) :
      (U.valᴴ * M) i 0 = (1 : Mat (n + 1)) i 0 * r := by
    rw [← hU, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [hM k, mul_assoc]
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · simpa using hcol 0
  · rfl
  · rename_i i
    specialize hcol i.succ
    rw [Matrix.one_apply_ne (Fin.succ_ne_zero i), zero_mul] at hcol
    exact hcol
  · rfl

/-- Compose a first-column unitary frame with a QR factorization on its residual block. -/
theorem assemble_positive_qr {n : ℕ} (U : Unitary (n + 1)) (M : Mat (n + 1)) (r : ℂ)
    (hM : ∀ i, M i 0 = U.val i 0 * r) (Q : Unitary n) (R : Mat n)
    (hQR : Q.val * R = tailBlock (U.valᴴ * M)) :
    (U * liftUnitary Q).val * headBlock r (fun j => (U.valᴴ * M) 0 j.succ) R = M := by
  have hU := Matrix.mem_unitaryGroup_iff.mp U.property
  change U.val * U.valᴴ = 1 at hU
  change (U.val * (liftUnitary Q).val) * _ = _
  rw [Matrix.mul_assoc, liftUnitary_mul_headBlock, hQR, ← star_mul_eq_headBlock U M r hM,
    ← Matrix.mul_assoc, hU, one_mul]

end HookRH.QR
