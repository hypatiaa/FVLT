import Mathlib
namespace CrossHalf
open Finset

theorem apart (x z y h : ℝ) (a : x ≤ y+h) (b : y+h < z) : x ≠ z :=
  ne_of_lt (lt_of_le_of_lt a b)

theorem balance (a b : ℝ) : (a+b)^2 = a^2+b^2+2*(a*b) := by ring

theorem record (b c : ℝ) (n : 0 ≤ c) (h : 2*b ≤ Real.sqrt (2*b^2+2*c^2) + 2*c) :
    b ≤ 4*c := by
  by_contra! e
  have u : (2*b-2*c)^2 ≤ (Real.sqrt (2*b^2+2*c^2))^2 := by
    have p : 0 ≤ 2*b-2*c := by linarith
    have q : 2*b-2*c ≤ Real.sqrt (2*b^2+2*c^2) := by linarith
    gcongr
  rw [Real.sq_sqrt (by positivity)] at u
  nlinarith [mul_pos (sub_pos.mpr e) (show 0 < b by linarith), sq_nonneg c]

theorem shift (a b t x : ℝ) (v : t ≤ 1)
    (d : a/10 ≤ b) (w : a*(9+t) ≤ 10*t*x) :
    a-b ≤ t*(x-b) := by
  nlinarith [mul_le_mul_of_nonneg_right d (sub_nonneg.mpr v)]

theorem stages : (2:ℝ)/3 ≤ 10^28/(10^28 + 9*9^28) := by norm_num

theorem twoFactors (h p q : ℝ) (l : h*2/5 < p) (o : p ≤ q) (a : p+q ≤ h) :
    p ≤ h/2 ∧ q < h*3/5 := by constructor <;> linarith

theorem doubleCost (a b : ℝ) (u : 0 ≤ a) (v : a ≤ 406/1000)
    (w : 182/1000 ≤ b) : (a^2-b^2)/2 < 66/1000 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr v) u, sq_nonneg (b-182/1000)]

theorem cost :
    (917:ℝ)/1000 + 66/1000 + (1+917/1000+66/1000)*(2/5* (1/10))^2/2 < 985/1000 := by norm_num

theorem later : (1/10 * (2/3:ℝ))^2/2 < 3/1000 := by norm_num

theorem rectangle {ι κ : Type} (s : Finset ι) (t : Finset κ) (a : ι → κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, a i j *
      ((∑ u ∈ s, ∑ v ∈ t, a u v) - (∑ v ∈ t, a i v) - (∑ u ∈ s, a u j) + a i j)) =
    (∑ i ∈ s, ∑ j ∈ t, a i j)^2 - (∑ i ∈ s, (∑ j ∈ t, a i j)^2)
      - (∑ j ∈ t, (∑ i ∈ s, a i j)^2) + ∑ i ∈ s, ∑ j ∈ t, (a i j)^2 := by
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, sq]
  congr 2
  rw [sum_comm]
  simp only [← sum_mul]


theorem rowChange (a b : ℝ) : a^2-b^2 = (a-b)*(a+b) := by ring

theorem overlapBudget (a b c h : ℝ) (u : |a| ≤ h)
    (v : |b| ≤ h) (w : |c| ≤ h) : |a+b-c| ≤ 3*h := by
  rw [abs_le] at u v w ⊢
  constructor <;> linarith

theorem gap (c g : ℝ) (a : 0 ≤ c) (b : c ≤ g+985/1000*c) :
    (15/1000*c)^2 ≤ g^2 := by
  have h : 15/1000*c ≤ g := by linarith
  gcongr

end CrossHalf
#print axioms CrossHalf.apart
#print axioms CrossHalf.balance
#print axioms CrossHalf.record
#print axioms CrossHalf.shift
#print axioms CrossHalf.stages
#print axioms CrossHalf.twoFactors
#print axioms CrossHalf.doubleCost
#print axioms CrossHalf.cost
#print axioms CrossHalf.later
#print axioms CrossHalf.rectangle
#print axioms CrossHalf.rowChange
#print axioms CrossHalf.overlapBudget
#print axioms CrossHalf.gap
