import Mathlib
namespace PoolCut
open Finset

theorem crossing (r s m b P : ℝ) (p : 0 < m)
    (h : m*r ≤ b) (u : b < m*s) (v : s-r ≤ P) :
    b/m-P < r ∧ r ≤ b/m ∧ b/m < s ∧ s ≤ b/m+P := by
  have x := (le_div_iff₀ p).mpr (by linarith : r*m ≤ b)
  have y := (div_lt_iff₀ p).mpr (by linarith : b < s*m)
  exact ⟨by linarith, x, y, by linarith⟩

theorem spacing (X M P m n b r : ℝ) (x : 0 < X) (p : 0 < m) (q : m ≤ n)
    (z : n ≤ 2*M) (w : X ≤ b) (g : 0 ≤ P)
    (a : b/m ≤ r+P) (c : r-P ≤ b/n) :
    n-m ≤ 8*M^2*P/X := by
  have y : 0 < n := by linarith
  rw [div_le_iff₀ p] at a
  rw [le_div_iff₀ y] at c
  rw [le_div_iff₀ x]
  have d : m*n ≤ 4*M^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right a y.le, mul_le_mul_of_nonneg_right c p.le,
    mul_le_mul_of_nonneg_right w (sub_nonneg.mpr q), mul_le_mul_of_nonneg_right d g]

theorem transition (X M P L E : ℝ) (m : 0 < M)
    (h : X ≤ E*L*M) (k : M*P ≤ L*E) :
    X/M + 8*M*P ≤ 9*L*E := by
  have a := (div_le_iff₀ m).mpr h
  linarith

variable {ι κ : Type}
theorem pooling (s : Finset ι) (t : Finset κ) (w : ι → κ → ℝ)
    (f : κ → ℝ) (B : ℝ) (h : ∀ j ∈ t, 0 ≤ f j)
    (cap : ∀ j ∈ t, ∑ i ∈ s, w i j ≤ B) :
    ∑ i ∈ s, ∑ j ∈ t, w i j * f j ≤ B * ∑ j ∈ t, f j := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (cap j hj) (h j hj)

theorem weighted (s : Finset ι) (x d : ι → ℝ) (h : ∀ i ∈ s, 0 < d i) :
    (∑ i ∈ s, x i)^2 ≤ (∑ i ∈ s, 1/d i) * ∑ i ∈ s, d i*(x i)^2 := by
  let a := fun i => 1/Real.sqrt (d i)
  let b := fun i => Real.sqrt (d i)*x i
  have u : ∑ i ∈ s, a i*b i = ∑ i ∈ s, x i := by
    refine sum_congr rfl fun i hi => ?_
    have p := Real.sqrt_pos.mpr (h i hi)
    dsimp [a,b]
    field_simp
  have v : ∑ i ∈ s, (a i)^2 = ∑ i ∈ s, 1/d i := by
    refine sum_congr rfl fun i hi => ?_
    simp [a,Real.sq_sqrt (h i hi).le]
  have z : ∑ i ∈ s, (b i)^2 = ∑ i ∈ s, d i*(x i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    simp [b,mul_pow,Real.sq_sqrt (h i hi).le]
  rw [← u, ← v, ← z]
  exact sum_mul_sq_le_sq_mul_sq s a b

theorem harmonic (q d : ℝ) (h : 0 < q) (j : 0 < d) :
    d/(q*d)^2 = (1/q^2)*(1/d) := by field_simp

theorem tail (P L E : ℝ) (h : 0 < P) (u : 0 < E) :
    L/(P*E)*P^2 = L*P/E := by field_simp

theorem boundary (P L E : ℝ) (h : 0 < P) (u : 0 < E) :
    (L/P*E)*P*(P/E^3) = L*P/E^2 := by field_simp

theorem margins (p : ℚ) (h : 71/1000 ≤ p) :
    17/100*(p+336/1000) < p-15/10000 ∧
    2/5 < p+1/3-2/1000 ∧
    (857:ℚ)^6/1000^6 < 2/5 ∧ (42:ℚ)/100*2 < 857/1000 := by
  norm_num
  all_goals constructor <;> linarith

end PoolCut
#print axioms PoolCut.crossing
#print axioms PoolCut.spacing
#print axioms PoolCut.transition
#print axioms PoolCut.pooling
#print axioms PoolCut.weighted
#print axioms PoolCut.harmonic
#print axioms PoolCut.tail
#print axioms PoolCut.boundary
#print axioms PoolCut.margins
