import Mathlib

namespace MarkedLift
open Matrix Finset

variable {r : ℕ}

def base (s : Fin (r+1) → ℤ) (q : ℤ) : Matrix (Fin (r+1)) (Fin (r+1)) ℤ :=
  Matrix.of fun i j => if j = 0 then s i else if i = j then q else 0

def shear (c : Fin (r+1) → ℤ) : Matrix (Fin (r+1)) (Fin (r+1)) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem base_det (s : Fin (r+1) → ℤ) (q : ℤ) :
    (base s q).det = s 0 * q^r := by
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_succ]
    simp [base]
  · intro i j hij
    have h : i < j := hij
    have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) h).ne'
    simp [base,hj,h.ne]

theorem shear_det (c : Fin (r+1) → ℤ) : (shear c).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [shear]
  · intro i j hij
    have h : j < i := hij
    have hi : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) h).ne'
    simp [shear,hi,h.ne']

theorem lift_det (s c : Fin (r+1) → ℤ) (q : ℤ) :
    (base s q * shear c).det = s 0 * q^r := by
  rw [Matrix.det_mul,base_det,shear_det,mul_one]

theorem column (s c : Fin (r+1) → ℤ) (q : ℤ) (i j : Fin (r+1)) (hj : j ≠ 0) :
    (base s q * shear c) i j = c j * s i + if i = j then q else 0 := by
  have he (k : Fin (r+1)) : shear c k j =
      (if k = j then 1 else 0) + (if k = 0 then c j else 0) := by
    simp only [shear, Matrix.of_apply]
    split_ifs <;> simp_all
  simp only [Matrix.mul_apply,he,mul_add,Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [base,hj,mul_comm,add_comm]

theorem overlap (s c : Fin (r+1) → ℤ) (q : ℤ) (j : Fin (r+1))
    (hs : s 0 ≠ 0) (hc : c j ≠ 0) (hj : j ≠ 0) :
    (base s q * shear c) 0 j ≠ 0 := by
  rw [column s c q 0 j hj, ite_eq_right hj.symm, add_zero]
  exact mul_ne_zero hc hs

theorem residue_support (a q z s : ℤ) (hs : s^2 = 1) (ha : ¬ q ∣ a) :
    a*s + q*z ≠ 0 := by
  intro he
  apply ha
  refine ⟨-z*s, ?_⟩
  linear_combination s*he - a*hs

theorem orientation (b w : ℝ) (f : ℝ → ℝ)
    (hp : f 1 = b + w) (hm : f (-1) = b - w) :
    min (f 1) (f (-1)) ≤ b := by
  rw [hp,hm,min_le_iff]
  rcases le_total w 0 with h | h
  · left; linarith
  · right; linarith

-- Test aI-bK on the all-ones vector, where all entries of K are at least one.
theorem shift_floor (d a b total : ℝ) (hd : 0 < d) (hb : 0 ≤ b)
    (ht : d^2 ≤ total) (h : 0 ≤ a*d-b*total) :
    b*d ≤ a := by
  apply le_of_mul_le_mul_right _ hd
  nlinarith [mul_le_mul_of_nonneg_left ht hb]

theorem relative_gain (d a b total scale : ℝ) (hd : 0 < d) (hb : 0 ≤ b)
    (ht : d^2 ≤ total) (h : 0 ≤ a*d-b*total)
    (hs : a*d ≤ scale) (hp : 0 < scale) :
    b / scale ≤ 1 / d^2 := by
  rw [div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (shift_floor d a b total hd hb ht h) hd.le]

-- At least half of the directions pay the same multiplicity in a dimension budget.
theorem rank_budget (r d m c : ℝ) (hd : 0 < d) (hm : 0 ≤ m)
    (hr : d ≤ 2*r) (h : r*m ≤ c*d) :
    m ≤ 2*c := by
  apply le_of_mul_le_mul_right _ hd
  nlinarith [mul_le_mul_of_nonneg_left hr hm]

theorem multiplier_cap (d a b total scale n m density : ℝ) (hd : 0 < d) (hb : 0 ≤ b)
    (ht : d^2 ≤ total) (h : 0 ≤ a*d-b*total)
    (hs : a*d ≤ scale) (hp : 0 < scale)
    (hm : m = n^2 * (b / scale)) (hc : n^2 ≤ density*d^2) :
    m ≤ density := by
  have H := mul_le_mul_of_nonneg_left (relative_gain d a b total scale hd hb ht h hs hp)
    (sq_nonneg n)
  rw [hm]
  refine H.trans ?_
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  exact hc

-- G is the geometric mean of the squared covolume, bounded from above
-- by the coordinate Hadamard estimate times the index factor.
theorem coarse_floor (d q G : ℝ) (h : G ≤ (4*d+2)*q^2) :
    4*d^2 ≤ 4*d^2+(4*d+2)*q^2-G := by
  linarith

-- Even exact orientation costs in a nonpivot column cannot remove this loss
-- at q ≤ d/8. The pivot is handled separately.
theorem column_floor (d q G b : ℝ) (hq : 0 ≤ q) (hs : 8*q ≤ d)
    (hg : G ≤ (4*d+2)*q^2)
    (hb : 4*d^2+(4*d-2)*q^2-12*d*q ≤ b) :
    2*d^2 ≤ b-G := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hq, sq_nonneg (d-8*q)]

theorem pivot_floor (d q G : ℝ) (hd : 1 ≤ d) (hq : 4*q^2 ≤ d)
    (hg : G ≤ (4*d+2)*q^2) : 2*d^2 ≤ 4*d^2-G := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 4*d+2 by linarith),
    mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d by linarith)]

-- The scalar determinant comparison accepts every candidate in the trivial interval.
theorem accepts_all (n : ℕ) (d q G w : ℝ) (B : Fin n → ℝ)
    (hd : 1 ≤ d) (hq : 0 ≤ q) (hs : 8*q ≤ d) (hsmall : 4*q^2 ≤ d)
    (hg0 : 0 ≤ G) (hg : G ≤ (4*d+2)*q^2)
    (hb : ∀ i, B i = 4*d^2 ∨ 4*d^2+(4*d-2)*q^2-12*d*q ≤ B i)
    (hw : w ≤ 2*d^2) :
    G^n ≤ ∏ i, (B i-w) := by
  have H : ∀ i, G ≤ B i-w := by
    intro i
    rcases hb i with hp|hp
    · linarith [pivot_floor d q G hd hsmall hg]
    · linarith [column_floor d q G (B i) hq hs hg hp]
  have aux (S : Finset (Fin n)) : G^S.card ≤ ∏ i ∈ S, (B i-w) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, pow_succ']
      exact mul_le_mul (H i) ih (pow_nonneg hg0 _) (hg0.trans (H i))
  simpa using aux Finset.univ

end MarkedLift

#print axioms MarkedLift.base_det
#print axioms MarkedLift.shear_det
#print axioms MarkedLift.lift_det
#print axioms MarkedLift.column
#print axioms MarkedLift.overlap
#print axioms MarkedLift.residue_support
#print axioms MarkedLift.orientation
#print axioms MarkedLift.shift_floor
#print axioms MarkedLift.relative_gain
#print axioms MarkedLift.rank_budget
#print axioms MarkedLift.multiplier_cap
#print axioms MarkedLift.coarse_floor
#print axioms MarkedLift.column_floor
#print axioms MarkedLift.pivot_floor
#print axioms MarkedLift.accepts_all
