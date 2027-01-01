import Mathlib
namespace OneSibling
open Finset

theorem sameSide {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i*g j) =
    (∑ i ∈ s, f i)*(∑ j ∈ s, g j) - ∑ i ∈ s, f i*g i := by
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum, ← mul_sub, sum_erase_eq_sub hi]

theorem corner {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (M : ι → κ → ℝ)
    (i : ι) (j : κ) (hi : i ∈ s) (hj : j ∈ t) :
    (∑ k ∈ s.erase i, ∑ l ∈ t.erase j, M k l) =
    (∑ k ∈ s, ∑ l ∈ t, M k l) - (∑ l ∈ t, M i l) - (∑ k ∈ s, M k j) + M i j := by
  simp only [sum_erase_eq_sub hj, sum_sub_distrib, sum_erase_eq_sub hi]
  ring

theorem opposite {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (M : ι → κ → ℝ)
    (i : ι) (j : κ) (hi : i ∈ s) (hj : j ∈ t) :
    (∑ k ∈ s.erase i, ∑ l ∈ t.erase j, M i l*M k j) =
    ((∑ l ∈ t, M i l)-M i j)*((∑ k ∈ s, M k j)-M i j) := by
  simp_rw [← sum_mul]
  rw [← mul_sum, sum_erase_eq_sub hi, sum_erase_eq_sub hj]

theorem duplicate (k : ℕ) (h : k ≤ 6) :
    2*(k - (if k=0 then 0 else 1)) ≤ k*(k-1) := by
  interval_cases k <;> decide

theorem weightedRows (u v : ℝ) : 2*|u*v| ≤ u^2+v^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|u|-|v|), sq_abs u, sq_abs v]

theorem secondMoment (F A : ℝ) (p : 0 ≤ F) (q : F ≤ A) :
    F^2 ≤ A*F := by nlinarith

theorem degree (H X : ℝ) (h : 0 < H) (x : 0 < X)
    (w : H^3 ≤ X^2) : (X/H)^3 ≥ X := by
  rw [div_pow, ge_iff_le, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left w x.le]

theorem wedge (H T L R : ℝ) (h : 0 < L) (r : 0 < R) (p : 0 ≤ T)
    (q : T ≤ L) : H * (T/R) * (H*T/L^2) ≤ H^2/R := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (show T^2 ≤ L^2 by gcongr) (sq_nonneg H)]

theorem absorb (a b e : ℝ) (p : 0 < e) :
    a*b ≤ e*a^2 + b^2/(4*e) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2*e*a-b)]

theorem close (b r k : ℝ) (u : b^2 ≤ r+k*b)
    (v : k*b ≤ (1/2)*b^2+k^2/2) : b^2 ≤ 2*r+k^2 := by linarith


theorem tripleReserve : (6:ℝ)*(1/25+1/10) < 1 := by norm_num

theorem twoParents (x a b p q : ℕ) (h : x = a*p) (k : x = b*q)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (d : a ≠ b) : p*q ∣ x := by
  have ne : p ≠ q := by
    intro e
    apply d
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    rw [← h, k, e]
  apply (Nat.coprime_primes hp hq |>.mpr ne).mul_dvd_of_dvd_of_dvd
  · exact ⟨a, by rw [h, mul_comm]⟩
  · exact ⟨b, by rw [k, mul_comm]⟩

theorem band (X H T a p : ℝ) (lo : X < a*p) (hi : a*p ≤ 2*X)
    (w : a ≤ H) (v : H ≤ T*a) (t : 0 ≤ T) (q : 0 ≤ p) :
    X < H*p ∧ H*p ≤ T*(2*X) := by
  constructor
  · nlinarith
  · calc
      _ ≤ T*a*p := by gcongr
      _ = T*(a*p) := by ring
      _ ≤ _ := by gcongr

theorem twoGapCost (X T L : ℝ) :
    X*(T/L^2)*(T/L^2) = X*T^2/L^4 := by ring

theorem scale (b a c : ℝ) (p : b^2 ≤ a+c*b) : b^2 ≤ 2*a+c^2 := by
  nlinarith [sq_nonneg (b-c)]
end OneSibling
#print axioms OneSibling.sameSide
#print axioms OneSibling.corner
#print axioms OneSibling.opposite
#print axioms OneSibling.duplicate
#print axioms OneSibling.weightedRows
#print axioms OneSibling.secondMoment
#print axioms OneSibling.degree
#print axioms OneSibling.wedge
#print axioms OneSibling.absorb
#print axioms OneSibling.close
#print axioms OneSibling.tripleReserve
#print axioms OneSibling.twoParents
#print axioms OneSibling.band
#print axioms OneSibling.twoGapCost
#print axioms OneSibling.scale
