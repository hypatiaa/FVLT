import GramLift
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
open Matrix Finset GramLift
namespace GramDet
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem lower (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1+f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+f i by linarith [hf i])
    nlinarith [mul_nonneg (hf i) (sum_nonneg (s:=s) (fun j _ => hf j))]

omit [Fintype ι] in
theorem upper (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i ∈ s, (1+f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,Real.exp_add]
    exact mul_le_mul_of_nonneg_left ih (by linarith [hf i]) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (f i)]) (Real.exp_pos _).le)

theorem determinant {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    (1+A).det = ∏ i, (1+h.eigenvalues i) := by
  have e := Matrix.eval_charpoly A (-1)
  rw [h.charpoly_eq,Polynomial.eval_prod, map_neg,map_one,
    show -(1 : Matrix ι ι ℝ)-A = -(1+A) by abel,Matrix.det_neg] at e
  have d : (∏ i, Polynomial.eval (-1:ℝ) (Polynomial.X - Polynomial.C (h.eigenvalues i))) =
      (-1)^Fintype.card ι * ∏ i, (1+h.eigenvalues i) := by
    rw [← Finset.card_univ,← prod_const,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp
    ring
  apply mul_left_cancel₀ (show (-1:ℝ)^Fintype.card ι ≠ 0 by positivity)
  exact e.symm.trans d

theorem bounds {A : Matrix ι ι ℝ} (h : A.PosSemidef) :
    1 + A.trace ≤ (1+A).det ∧ (1+A).det ≤ Real.exp A.trace := by
  rw [determinant h.isHermitian,h.isHermitian.trace_eq_sum_eigenvalues]
  change 1 + ∑ i, h.isHermitian.eigenvalues i ≤ _ ∧ _ ≤ Real.exp (∑ i, h.isHermitian.eigenvalues i)
  refine ⟨lower univ _ h.eigenvalues_nonneg,?_⟩
  exact upper univ _ h.eigenvalues_nonneg

def D (n : ℕ) (t : ℝ) := (1 + t^2 • ((B n)ᵀ * B n)).det

theorem sandwich (n : ℕ) (t : ℝ) :
    1 + t^2*T n ≤ D n t ∧ D n t ≤ Real.exp (t^2*T n) := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self (B n)).smul (sq_nonneg t)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have e := bounds h
  rw [Matrix.trace_smul,GramLift.trace_eq,smul_eq_mul] at e
  exact e

theorem transfer {n : ℕ} (hn : 1 ≤ n) {L C : ℝ} (hl : 0 < L) (hc : 1 ≤ C)
    (h : D n L⁻¹ ≤ C) :
    |WeilGram.form (K n) (fun x => f x.val)| ≤ L*Real.sqrt (C-1) := by
  apply bothSigns n hn (by positivity)
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hc)]
  have e := (sandwich n L⁻¹).1.trans h
  rw [inv_pow, inv_mul_eq_div] at e
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < L^2)).mp (by linarith)

end
#print axioms lower
#print axioms upper
#print axioms determinant
#print axioms bounds
#print axioms sandwich
#print axioms transfer
end GramDet
