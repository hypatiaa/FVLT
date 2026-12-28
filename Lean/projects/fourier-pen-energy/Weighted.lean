import Mathlib
open Finset
namespace Shell

-- Twice the cosine on the 12-clock, with r = sqrt 3.
def kernel (r : ℝ) (i : ℕ) : ℝ :=
  match i % 12 with
  | 0 => 2
  | 1 | 11 => r
  | 2 | 10 => 1
  | 4 | 8 => -1
  | 5 | 7 => -r
  | 6 => -2
  | _ => 0

def ramp (k b : ℕ) : ℝ := -(((k*b)%12 : ℕ) : ℝ)
def row (r : ℝ) (f a k : ℕ) : ℝ :=
  ∑ b ∈ range 12, ramp (k%12) b * kernel r (f*(a+12-b))


def mom (e : ℕ) (j : ℕ) : ℝ :=
  if j=1 then 1 else if j=5 then (if e=2 then -1 else 1)
  else if j=7 then (if e=1 then -1 else 1)
  else if j=11 then (if e=0 then 1 else -1) else 0

noncomputable def sector (r : ℝ) (f a : ℕ) (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range n, w k * row r f a k) / 144

def M (e n : ℕ) (w : ℕ → ℝ) := ∑ k ∈ range n, w k * mom e (k%12)

noncomputable def amp (r e t m u v : ℝ) := (2*t*u+r*(e*m+t*v))/24

set_option maxHeartbeats 2000000

theorem s1_1 (r : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    sector r 1 1 n w = amp (1*r) (1) (1) (M 0 n w) (M 1 n w) (M 2 n w) := by
  have hrow (k : ℕ) : row r 1 1 k = 6*(2*(1)*mom 1 (k%12)+(1*r)*((1)*mom 0 (k%12)+(1)*mom 2 (k%12))) := by
    have hh : k%12 < 12 := Nat.mod_lt _ (by decide)
    unfold row
    generalize k%12 = j at *
    interval_cases j <;> norm_num [sum_range_succ,ramp,kernel,mom] <;> ring
  unfold sector amp M
  simp_rw [hrow, mul_add, sum_add_distrib]
  simp only [mul_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem s1_5 (r : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    sector r 5 1 n w = amp (-1*r) (1) (1) (M 0 n w) (M 1 n w) (M 2 n w) := by
  have hrow (k : ℕ) : row r 5 1 k = 6*(2*(1)*mom 1 (k%12)+(-1*r)*((1)*mom 0 (k%12)+(1)*mom 2 (k%12))) := by
    have hh : k%12 < 12 := Nat.mod_lt _ (by decide)
    unfold row
    generalize k%12 = j at *
    interval_cases j <;> norm_num [sum_range_succ,ramp,kernel,mom] <;> ring
  unfold sector amp M
  simp_rw [hrow, mul_add, sum_add_distrib]
  simp only [mul_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem s5_1 (r : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    sector r 1 5 n w = amp (1*r) (-1) (1) (M 0 n w) (M 1 n w) (M 2 n w) := by
  have hrow (k : ℕ) : row r 1 5 k = 6*(2*(1)*mom 1 (k%12)+(1*r)*((-1)*mom 0 (k%12)+(1)*mom 2 (k%12))) := by
    have hh : k%12 < 12 := Nat.mod_lt _ (by decide)
    unfold row
    generalize k%12 = j at *
    interval_cases j <;> norm_num [sum_range_succ,ramp,kernel,mom] <;> ring
  unfold sector amp M
  simp_rw [hrow, mul_add, sum_add_distrib]
  simp only [mul_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem s5_5 (r : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    sector r 5 5 n w = amp (-1*r) (-1) (1) (M 0 n w) (M 1 n w) (M 2 n w) := by
  have hrow (k : ℕ) : row r 5 5 k = 6*(2*(1)*mom 1 (k%12)+(-1*r)*((-1)*mom 0 (k%12)+(1)*mom 2 (k%12))) := by
    have hh : k%12 < 12 := Nat.mod_lt _ (by decide)
    unfold row
    generalize k%12 = j at *
    interval_cases j <;> norm_num [sum_range_succ,ramp,kernel,mom] <;> ring
  unfold sector amp M
  simp_rw [hrow, mul_add, sum_add_distrib]
  simp only [mul_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem s7_1 (r : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    sector r 1 7 n w = amp (1*r) (-1) (-1) (M 0 n w) (M 1 n w) (M 2 n w) := by
  have hrow (k : ℕ) : row r 1 7 k = 6*(2*(-1)*mom 1 (k%12)+(1*r)*((-1)*mom 0 (k%12)+(-1)*mom 2 (k%12))) := by
    have hh : k%12 < 12 := Nat.mod_lt _ (by decide)
    unfold row
    generalize k%12 = j at *
    interval_cases j <;> norm_num [sum_range_succ,ramp,kernel,mom] <;> ring
  unfold sector amp M
  simp_rw [hrow, mul_add, sum_add_distrib]
  simp only [mul_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem s7_5 (r : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    sector r 5 7 n w = amp (-1*r) (-1) (-1) (M 0 n w) (M 1 n w) (M 2 n w) := by
  have hrow (k : ℕ) : row r 5 7 k = 6*(2*(-1)*mom 1 (k%12)+(-1*r)*((-1)*mom 0 (k%12)+(-1)*mom 2 (k%12))) := by
    have hh : k%12 < 12 := Nat.mod_lt _ (by decide)
    unfold row
    generalize k%12 = j at *
    interval_cases j <;> norm_num [sum_range_succ,ramp,kernel,mom] <;> ring
  unfold sector amp M
  simp_rw [hrow, mul_add, sum_add_distrib]
  simp only [mul_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem s11_1 (r : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    sector r 1 11 n w = amp (1*r) (1) (-1) (M 0 n w) (M 1 n w) (M 2 n w) := by
  have hrow (k : ℕ) : row r 1 11 k = 6*(2*(-1)*mom 1 (k%12)+(1*r)*((1)*mom 0 (k%12)+(-1)*mom 2 (k%12))) := by
    have hh : k%12 < 12 := Nat.mod_lt _ (by decide)
    unfold row
    generalize k%12 = j at *
    interval_cases j <;> norm_num [sum_range_succ,ramp,kernel,mom] <;> ring
  unfold sector amp M
  simp_rw [hrow, mul_add, sum_add_distrib]
  simp only [mul_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem s11_5 (r : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    sector r 5 11 n w = amp (-1*r) (1) (-1) (M 0 n w) (M 1 n w) (M 2 n w) := by
  have hrow (k : ℕ) : row r 5 11 k = 6*(2*(-1)*mom 1 (k%12)+(-1*r)*((1)*mom 0 (k%12)+(-1)*mom 2 (k%12))) := by
    have hh : k%12 < 12 := Nat.mod_lt _ (by decide)
    unfold row
    generalize k%12 = j at *
    interval_cases j <;> norm_num [sum_range_succ,ramp,kernel,mom] <;> ring
  unfold sector amp M
  simp_rw [hrow, mul_add, sum_add_distrib]
  simp only [mul_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

noncomputable def cross (r : ℝ) (n : ℕ) (w : ℕ → ℝ) (a : ℕ) :=
  let x := sector r 1 a n w
  let y := sector r 5 a n w
  (x+y)^2 - (x^2+y^2)

theorem mean_cross (r : ℝ) (hr : r^2=3) (n : ℕ) (w : ℕ → ℝ) :
    (cross r n w 1 + cross r n w 5 + cross r n w 7 + cross r n w 11)/4 =
    (4*(M 1 n w)^2 - 3*((M 0 n w)^2+(M 2 n w)^2))/288 := by
  simp only [cross, s1_1,s1_5,s5_1,s5_5,s7_1,s7_5,s11_1,s11_5,amp]
  linear_combination -((M 0 n w)^2+(M 2 n w)^2)/288 * hr
end Shell
#print axioms Shell.mean_cross
