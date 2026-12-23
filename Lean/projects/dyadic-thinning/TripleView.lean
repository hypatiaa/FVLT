import Mathlib.Tactic
namespace ThreeViews
-- Squared half chord on the sphere, squared flat step, squared
-- hyperbolic half-sinh. Inputs are squared norms and squared displacement.
noncomputable section
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def pole (k : ℝ) (u : E) : ℝ := (1-k*‖u‖^2)/(1+k*‖u‖^2)
def liftVec (k : ℝ) (u : E) : E := (2/(1+k*‖u‖^2)) • u
theorem shell (k : ℝ) (u : E) (h : 1+k*‖u‖^2 ≠ 0) :
    pole k u ^ 2 + k * ⟪liftVec k u, liftVec k u⟫ = 1 := by
  unfold pole liftVec
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp
  ring
def plus (a b d : ℝ) := d / ((1+a)*(1+b))
def minus (a b d : ℝ) := d / ((1-a)*(1-b))
theorem models (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ia : a < 1) (ib : b < 1) :
    (1-((1-a)*(1-b)+4*p)/((1+a)*(1+b)))/2 = plus a b (a+b-2*p) ∧
    (((1+a)*(1+b)-4*p)/((1-a)*(1-b))-1)/2 = minus a b (a+b-2*p) := by
  have h : 0 < 1-a := by linarith
  have k : 0 < 1-b := by linarith
  unfold plus minus
  constructor <;> field_simp <;> ring
theorem vectors (u v : E) (hu : ‖u‖^2 < 1) (hv : ‖v‖^2 < 1) :
    (1-(pole 1 u * pole 1 v + ⟪liftVec 1 u, liftVec 1 v⟫))/2 =
      plus (‖u‖^2) (‖v‖^2) (‖u-v‖^2) ∧
    (pole (-1) u * pole (-1) v - ⟪liftVec (-1) u, liftVec (-1) v⟫ - 1)/2 =
      minus (‖u‖^2) (‖v‖^2) (‖u-v‖^2) := by
  have ha : 0 < 1-‖u‖^2 := by linarith
  have hb : 0 < 1-‖v‖^2 := by linarith
  unfold pole liftVec plus minus
  rw [norm_sub_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,one_mul,neg_one_mul,sub_neg_eq_add,← sub_eq_add_neg]
  constructor <;> field_simp <;> ring
#print axioms shell
#print axioms vectors
theorem compare (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ia : a < 1)
    (ib : b < 1) (hd : 0 ≤ d) :
    plus a b d ≤ d ∧ d ≤ minus a b d := by
  unfold plus minus
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < (1+a)*(1+b))).mpr
    exact le_mul_of_one_le_right hd (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  · apply (le_div_iff₀ (mul_pos (sub_pos.mpr ia) (sub_pos.mpr ib))).mpr
    exact mul_le_of_le_one_right hd (by nlinarith [mul_nonneg ha (sub_nonneg.mpr ib.le)])
-- The two curved readings recover the unordered radial pair when d > 0.
theorem recover (a b d : ℝ) (hd : 0 < d) :
    d / plus a b d - d / minus a b d = 2*(a+b) ∧
    d / plus a b d + d / minus a b d = 2*(1+a*b) := by
  unfold plus minus
  rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_div_cancel_left₀ _ hd.ne', mul_div_cancel_left₀ _ hd.ne']
  constructor <;> ring
def readings (a b d : ℝ) := (plus a b d, d, minus a b d)
theorem reversal (a b d : ℝ) :
    readings a b d = readings b a d := by
  unfold readings plus minus
  rw [mul_comm (1+a),mul_comm (1-a)]
theorem ambiguity :
    readings (1/16) (1/4) (1/16) = readings (1/4) (1/16) (1/16) ∧
    (1/4:ℝ)-1/16 > 0 ∧ (1/16:ℝ)-1/4 < 0 := by
  exact ⟨reversal .., by norm_num, by norm_num⟩
-- Three unsigned readings plus the old radius give an exact update.
theorem advance (a b d : ℝ) (hd : 0 < d) :
    b-a = (d / plus a b d - d / minus a b d)/2 - 2*a := by
  rw [(recover a b d hd).1]; ring
-- Entrywise signed arithmetic is essential even when every endpoint
-- has all three spatial coordinates. Constant signs are a control.
theorem coherent (n : ℕ) :
    (n:ℝ)^3 ≤ ∑ i ∈ Finset.range (2*n), ((2*n-1-i:ℕ):ℝ)^2 := by
  calc
    _ = ∑ _i ∈ Finset.range n, (n:ℝ)^2 := by simp; ring
    _ ≤ ∑ i ∈ Finset.range n, ((2*n-1-i:ℕ):ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      have t : n ≤ 2*n-1-i := by omega
      gcongr
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros; positivity)
theorem noQuadraticScale :
    ¬ ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      (∑ i ∈ Finset.range (2*n), ((2*n-1-i:ℕ):ℝ)^2)^3 ≤ (C:ℝ)*((n:ℝ)^2)^4 := by
  rintro ⟨C,h⟩
  let n := C+1
  have hn : (C:ℝ) < n := by exact_mod_cast Nat.lt_succ_self C
  have hpos : 0 < (n:ℝ) := by positivity
  have t := le_trans (pow_le_pow_left₀ (by positivity) (coherent n) 3) (h n (by omega))
  nlinarith [mul_lt_mul_of_pos_right hn (show 0 < (n:ℝ)^8 by positivity)]
variable (budget : ℕ → ℕ)
def power (x : ℕ) (R : ℝ) := (budget x:ℝ)/R
theorem step (x y : ℕ) (R D : ℝ) (hR : 0 < R) (hD : 0 < D) :
    (budget y:ℝ) - budget x = R *
      ((D / plus (power budget x R) (power budget y R) D - D / minus (power budget x R) (power budget y R) D)/2
       - 2*power budget x R) := by
  rw [← advance _ _ _ hD]
  unfold power
  field_simp
theorem drift (X : ℕ → ℕ) (n : ℕ) :
    (budget (X n):ℤ) - budget (X 0) =
    ∑ t ∈ Finset.range n, ((budget (X (t+1)):ℤ) - budget (X t)) := by
  exact (Finset.sum_range_sub (fun t => (budget (X t):ℤ)) n).symm
#print axioms step
#print axioms drift
#print axioms reversal
#print axioms ambiguity
#print axioms advance
#print axioms coherent
#print axioms noQuadraticScale
#print axioms models
#print axioms compare
#print axioms recover
end
end ThreeViews


