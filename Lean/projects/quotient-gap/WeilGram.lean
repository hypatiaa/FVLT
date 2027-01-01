import EdgeShift
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
open Finset ArithmeticFunction
open scoped ArithmeticFunction zeta Moebius
namespace WeilGram
noncomputable section

theorem inverse (n : ℕ) :
    (∑ d ∈ n.divisors, (moebius d : ℝ)) = if n=1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (show (moebius : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 by
      rw [mul_comm, coe_zeta_mul_coe_moebius])
  change ((moebius : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n = _ at h
  rw [coe_mul_zeta_apply] at h
  simpa [ArithmeticFunction.one_apply] using h

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def form (K : Matrix ι ι ℝ) (x : ι → ℝ) := dotProduct x (K.mulVec x)

theorem transport (Z R K : Matrix ι ι ℝ) (x : ι → ℝ) (hi : R * Z = 1) :
    form (R.transpose * K * R) (Z.mulVec x) = form K x := by
  unfold form
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hi, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]

theorem identityEntry (Z R K : Matrix ι ι ℝ) (x : ι → ℝ) (e : ι)
    (hi : R * Z = 1) (hx : Z.mulVec x = Pi.single e 1) :
    form K x = (R.transpose * K * R) e e := by
  rw [← transport Z R K x hi, hx]
  simp [form, dotProduct, Matrix.mulVec, Pi.single_apply]

omit [DecidableEq ι] in
theorem traceBudget (H : Matrix ι ι ℝ) (e : ι) :
    H e e ^ 2 ≤ ∑ a, ∑ b, H a b ^ 2 := by
  calc
    _ ≤ ∑ b, H e b ^ 2 := single_le_sum (f := fun b => H e b ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ e)
    _ ≤ _ := single_le_sum (f := fun a => ∑ b, H a b ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ e)

theorem both (Z R K : Matrix ι ι ℝ) (x : ι → ℝ) (e : ι) (B : ℝ)
    (hi : R * Z = 1) (hx : Z.mulVec x = Pi.single e 1)
    (hb : 0 ≤ B) (h : (∑ a, ∑ b, (R.transpose * K * R) a b ^ 2) ≤ B^2) :
    |form K x| ≤ B := by
  rw [identityEntry Z R K x e hi hx]
  have t := (traceBudget (R.transpose * K * R) e).trans h
  exact le_of_sq_le_sq (by rwa [sq_abs]) hb

omit [DecidableEq ι] in
theorem tail (H : Matrix ι ι ℝ) (w : ι → ℝ) (C : ℝ) (s : Finset ι)
    (h : ∀ a b, H a b ^ 2 ≤ C*w a*w b) :
    (∑ a ∈ s, ∑ b, H a b ^ 2) ≤ C*(∑ a ∈ s, w a)*(∑ b, w b) := by
  rw [Finset.mul_sum s w C, sum_mul]
  exact sum_le_sum fun a _ => by
    rw [mul_sum]
    exact sum_le_sum fun b _ => h a b

theorem gram (Z R K : Matrix ι ι ℝ) (hi : Z * R = 1) :
    R.transpose * (Z.transpose * Z + K) * R = 1 + R.transpose * K * R := by
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      hi, Matrix.transpose_one, Matrix.one_mul, hi]

omit [DecidableEq ι] in
theorem energy (H : Matrix ι ι ℝ) :
    Matrix.trace (H.transpose * H) = ∑ a, ∑ b, H a b ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact sum_comm

theorem truncated (Z R K : Matrix ι ι ℝ) (y : ι → ℝ) (hi : R * Z = 1)
    (hy : K.mulVec y = 0) :
    (R.transpose * K * R).mulVec (Z.mulVec y) = 0 := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hi, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]

theorem recover (H : Matrix ι ι ℝ) (a : ι → ℝ) (e : ι)
    (ha : H.mulVec a = 0) (he : a e = 1) :
    H e e = -∑ i ∈ univ.erase e, H e i * a i := by
  have h := congrFun ha e
  change ∑ i, H e i * a i = 0 at h
  rw [← add_sum_erase univ (fun i => H e i * a i) (mem_univ e), he, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h
end
end WeilGram
#print axioms WeilGram.inverse
#print axioms WeilGram.transport
#print axioms WeilGram.identityEntry
#print axioms WeilGram.traceBudget
#print axioms WeilGram.both
#print axioms WeilGram.tail
#print axioms WeilGram.gram
#print axioms WeilGram.energy
#print axioms WeilGram.truncated
#print axioms WeilGram.recover
