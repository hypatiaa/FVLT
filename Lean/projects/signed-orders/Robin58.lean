import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Finset ArithmeticFunction
namespace Robin58
noncomputable section
def coeff (d : ℕ) : ℝ := (moebius d : ℝ) / Real.sqrt d
def sigma (W : ℕ) : ℝ := ∑ d ∈ W.divisors, (d : ℝ)
theorem mass (W : ℕ) (hw : Squarefree W) :
    (∑ d ∈ W.divisors, coeff d ^ 2) = sigma W / W := by
  have hW : (W:ℝ) ≠ 0 := by exact_mod_cast hw.ne_zero
  rw [eq_div_iff hW, sum_mul, sigma, ← Nat.sum_div_divisors W (fun d => (d : ℝ))]
  apply sum_congr rfl
  intro d hd
  have dd := (Nat.mem_divisors.mp hd).1
  have pos : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have e : (moebius d : ℝ)^2 = 1 := by
    exact_mod_cast (moebius_sq.trans (ite_eq_left (hw.squarefree_of_dvd dd)))
  have c : (d : ℝ) * ((W/d:ℕ):ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' dd
  rw [coeff,div_pow,e,Real.sq_sqrt (Nat.cast_nonneg _), div_mul_eq_mul_div, one_mul,
    div_eq_iff pos,mul_comm]
  exact c.symm

theorem budget (W : ℕ) (hw : Squarefree W) (f : ℕ → ℝ) :
    (∑ d ∈ W.divisors, coeff d * f d)^2 ≤
      (sigma W / W) * ∑ d ∈ W.divisors, (f d)^2 := by
  rw [← mass W hw]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

#print axioms mass
#print axioms budget
end
end Robin58
