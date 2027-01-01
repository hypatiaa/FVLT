import Mathlib
namespace SiblingBox
open Finset

theorem overlap (x v u w y h : ℝ) :
    ((y < x ∧ x ≤ y+h) ∧ (y < v ∧ v ≤ y+h) ∧
     (y+h < u ∧ u ≤ y+2*h) ∧ (y+h < w ∧ w ≤ y+2*h)) ↔
    (max (max x v) (max (u-h) (w-h))-h ≤ y ∧
      y < min (min x v) (min (u-h) (w-h))) := by
  simp only [max_le_iff, lt_min_iff, sub_le_iff_le_add, lt_sub_iff_add_lt]
  constructor <;> intro z <;> split_ands <;> linarith

theorem width (a b h : ℝ) (p : b ≤ a) (q : 0 ≤ h) :
    max 0 (h-(a-b)) ≤ h := by
  rw [max_le_iff]; constructor <;> linarith

theorem siblingGap (a p q : ℤ) : a*q-a*p = a*(q-p) := by ring

theorem sign (a b : ℤ) (u : a^2 = 1) (v : b^2 = 1) :
    (-a)*(-b)*(-a)*(-b) = 1 := by
  calc
    _ = a^2*b^2 := by ring
    _ = 1 := by rw [u,v]; norm_num

theorem localFactor (f : ℝ) (u : 0 < f) :
    1 + 1/(f/(1-f)) = 1/f := by field_simp; ring

theorem mainTerm {ι : Type} (s : Finset ι) (g : ι → ℝ) (m : ι → ℝ)
    (u : ∀ i ∈ s, 0 < g i) (v : ∀ i ∈ s, m i ^ 2 = 1)
    (G : ℝ) (h : ∑ i ∈ s, g i = G) (p : 0 < G) :
    ∑ i ∈ s, ((m i * g i / G)^2 / g i) = 1/G := by
  calc
    _ = ∑ i ∈ s, g i / G^2 := by
      apply sum_congr rfl
      intro i hi
      rw [div_pow, mul_pow, v i hi, one_mul]
      have := u i hi
      field_simp
    _ = 1/G := by rw [← sum_div, h]; field_simp

theorem harmonic : (3:ℝ)*(1/9+1/6) ≤ 5/6 := by norm_num

theorem meanTail (H T a b : ℝ) (q : 0 < T) (r : 0 < b)
    (u : H^2 ≤ a*b*T) : H^2/(b*T) ≤ a := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem budget (H T L b : ℝ) (p : 0 < H) (q : 0 < L) (r : 0 < b) :
    H^4 / (L^2*b^2) * (b*T/H^2) = H^2*T/(L^2*b) := by field_simp

theorem common (g r s : ℝ) :
    (g*r)^2*(g*s)^2 = g^4*r^2*s^2 := by ring

theorem cubeTail (H D L : ℝ) (d : 0 < D) (l : 0 < L)
    (h : H^2 ≤ D^3*L^2) : H^4/(L^2*D^3) ≤ H^2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg H)]

theorem split (total paid rest : ℝ) (s : total = paid+rest) (p : 0 ≤ paid)
    (K : ℝ) (u : paid ≤ K) : rest ≤ total ∧ total ≤ rest+K := by
  constructor <;> linarith

theorem sieveSquare {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (b : ι → ℝ) (a : κ → ι → ℝ) (w : κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, b i * b j * (∑ r ∈ t, w r * a r i * a r j)) =
    ∑ r ∈ t, w r * (∑ i ∈ s, b i * a r i)^2 := by
  symm
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro r hr
  ring

theorem sieveLoss (H T L K : ℝ) (p : 0 < L) (q : 0 ≤ K)
    (u : T ≤ L^2) : K*(H^2*T/L^2) ≤ K*H^2 := by
  apply mul_le_mul_of_nonneg_left _ q
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left u (sq_nonneg H)

theorem dyadic (n : ℕ) : 1/(n+1:ℝ)^2 ≤ 2*(1/(n+1:ℝ)-1/(n+2:ℝ)) := by
  field_simp
  linarith

end SiblingBox
#print axioms SiblingBox.overlap
#print axioms SiblingBox.width
#print axioms SiblingBox.siblingGap
#print axioms SiblingBox.sign
#print axioms SiblingBox.localFactor
#print axioms SiblingBox.mainTerm
#print axioms SiblingBox.harmonic
#print axioms SiblingBox.meanTail
#print axioms SiblingBox.budget
#print axioms SiblingBox.common
#print axioms SiblingBox.cubeTail
#print axioms SiblingBox.split
#print axioms SiblingBox.sieveSquare
#print axioms SiblingBox.sieveLoss
#print axioms SiblingBox.dyadic
