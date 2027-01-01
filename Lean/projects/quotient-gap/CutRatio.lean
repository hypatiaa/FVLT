import Mathlib
namespace CutRatio
open Finset

theorem split (x y m r s b : ℕ) (p : 0 < m) (a : x = m*r) (c : y = m*s)
    (u : x ≤ b) (v : b < y) :
    r ≤ b/m ∧ b/m < s ∧ b/m - r < s-r := by
  have e : r ≤ b/m := (Nat.le_div_iff_mul_le p).mpr (by rw [mul_comm]; omega)
  have f : ¬s ≤ b/m := by
    rw [Nat.le_div_iff_mul_le p, mul_comm]
    omega
  omega

theorem code (L m t j : ℕ) (p : 0 < m) (q : m*t < 2*L)
    (u : j < t) : (m-1)*t+j < 2*L := by
  have hm := Nat.mul_le_mul_right t (show 1 ≤ m by omega)
  rw [one_mul] at hm
  rw [Nat.sub_mul, one_mul]
  omega

theorem unique (m n t j k : ℕ) (p : 0 < m) (q : 0 < n)
    (a : j < t) (b : k < t) (e : (m-1)*t+j = (n-1)*t+k) :
    m=n ∧ j=k := by
  have h : (m-1)*t = m*t-t := by rw [Nat.sub_mul, one_mul]
  have i : (n-1)*t = n*t-t := by rw [Nat.sub_mul, one_mul]
  have hm := Nat.mul_le_mul_right t (show 1 ≤ m by omega)
  have hn := Nat.mul_le_mul_right t (show 1 ≤ n by omega)
  rw [one_mul] at hm hn
  rcases lt_trichotomy m n with u|u|u
  · have := Nat.mul_le_mul_right t (show m ≤ n-1 by omega)
    omega
  · subst n; omega
  · have := Nat.mul_le_mul_right t (show n ≤ m-1 by omega)
    omega

theorem capacity {ι : Type} (s : Finset ι) (f : ι → ℕ) (L : ℕ)
    (a : Set.InjOn f s) (b : ∀ i ∈ s, f i < 2*L) : s.card ≤ 2*L := by
  classical
  have h : s.image f ⊆ range (2*L) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (b i hi)
  simpa [card_image_of_injOn a] using card_le_card h

theorem sign (m r s : ℤ) (a : m^2=1) : (m*r)*(m*s)=r*s := by
  linear_combination r*s*a

theorem read (a b : ℝ) :
    ((|a|+|b|-|a+b|)/2)*((|a|+|b|-|a+b|)/2+|a+b|) = max 0 (-a*b) := by
  have h : |a| * |b| = |a*b| := (abs_mul a b).symm
  have e : ((|a|+|b|-|a+b|)/2)*((|a|+|b|-|a+b|)/2+|a+b|) =
      (|a*b|-a*b)/2 := by
    linear_combination (sq_abs a)/4 + (sq_abs b)/4 - (sq_abs (a+b))/4 + h/2
  rw [e, neg_mul]
  grind

theorem stable (a b z x y : ℝ) (u : 0 ≤ a) (v : 0 ≤ b) (w : 0 ≤ z)
    (p : a*(a+z)=max 0 x) (q : b*(b+z)=max 0 y) :
    (a-b)^2 ≤ |x-y| := by
  have h : |max 0 x - max 0 y| ≤ |x-y| := by grind
  rw [← p, ← q] at h
  rcases le_total a b with l|l
  · nlinarith [neg_le_abs (a*(a+z)-b*(b+z)), mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 2*a+z by linarith)]
  · nlinarith [le_abs_self (a*(a+z)-b*(b+z)), mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 2*b+z by linarith)]

theorem tally {ι : Type} (s : Finset ι) (d e : ι → ℝ) (D : ℝ)
    (u : ∀ i ∈ s, d i ≤ e i + D) :
    ∑ i ∈ s, d i ≤ (∑ i ∈ s, e i) + s.card * D := by
  simpa [sum_add_distrib] using sum_le_sum u

theorem clip (d e t u : ℝ) (h : d ≤ e+u) :
    max 0 (d-(t+u)) ≤ max 0 (e-t) := by grind

theorem decay : (2:ℝ)*(6/7)^4 > 1 := by norm_num

theorem budget (a b c h : ℝ) (u : a ≤ b+c) (v : 8*b ≤ h) (w : 8*c ≤ h) :
    4*a ≤ h := by linarith
end CutRatio
#print axioms CutRatio.split
#print axioms CutRatio.code
#print axioms CutRatio.unique
#print axioms CutRatio.capacity
#print axioms CutRatio.sign
#print axioms CutRatio.read
#print axioms CutRatio.stable
#print axioms CutRatio.tally
#print axioms CutRatio.clip
#print axioms CutRatio.decay
#print axioms CutRatio.budget
