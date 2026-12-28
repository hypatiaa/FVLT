import Mathlib

namespace Dual19

theorem transfer (u e t : ℤ) :
    (u + t) + (e - t) = u + e := by ring

theorem safe_split (u old m e : ℤ)
    (a : old ≤ u) (b : 0 ≤ m) (c : m ≤ e) :
    let t := (u + m - old) / 2 - u + old
    old ≤ u + t ∧ 0 ≤ e - t ∧ (u + t) + (e - t) = u + e := by
  dsimp
  exact ⟨by omega, by omega, transfer _ _ _⟩

theorem balanced (u old m : ℤ) :
    let t := (u + m - old) / 2 - u + old
    m-t = u+t-old ∨ m-t = u+t-old+1 := by
  dsimp
  omega

theorem common_shift (u : Bool → ℤ) (e : Bool → Bool → ℤ)
    (i j : Bool) (he : ∀ a b, 0 ≤ e a b) :
    let old := min (u false) (u true)
    let m := min (e i false) (e i true)
    let t := (u i + m - old) / 2 - u i + old
    old ≤ u i + t ∧ 0 ≤ e i j - t ∧
      (u i + t) + (e i j - t) = u i + e i j := by
  apply safe_split
  · cases i <;> simp
  · exact le_min (he _ _) (he _ _)
  · cases j <;> simp

theorem global_lower (V E : Finset ℕ) (u : ℕ → Bool → ℤ)
    (w : ℕ → Bool → Bool → ℤ) (a b : ℕ → ℕ) (s : ℕ → Bool)
    (lower : ℕ → ℤ) (h : ∀ k ∈ E, ∀ i j, lower k ≤ w k i j) :
    (∑ i ∈ V, min (u i false) (u i true)) + (∑ k ∈ E, lower k) ≤
    (∑ i ∈ V, u i (s i)) + ∑ k ∈ E, w k (s (a k)) (s (b k)) := by
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    cases s i <;> simp
  · exact Finset.sum_le_sum fun k hk => h k hk _ _

theorem certificate (base demand offset exactCredit bound : ℤ)
    (row : offset + exactCredit ≤ base - 4*demand)
    (lower : bound ≤ exactCredit)
    (test : 0 ≤ offset + bound) : 4*demand ≤ base := by
  omega

theorem one_corner (p b : ℤ) (hb : 2 ≤ b) :
    (|p| ≤ b → |p-2| ≤ b ∨ |p+2| ≤ b) ∧
    (b < |p| → b < |p-2| ∨ b < |p+2|) := by
  simp only [abs_eq_max_neg]
  omega

theorem threshold_location (p b : ℤ)
    (inside : |p| ≤ b ∨ |p-2| ≤ b ∨ |p+2| ≤ b)
    (outside : b < |p| ∨ b < |p-2| ∨ b < |p+2|) :
    b-2 < |p| ∧ |p| ≤ b+2 := by
  simp only [abs_eq_max_neg] at *
  omega

theorem even_cut (p b : ℤ)
    (inside : |2*p| ≤ 2*b ∨ |2*p-2| ≤ 2*b ∨ |2*p+2| ≤ 2*b)
    (outside : 2*b < |2*p| ∨ 2*b < |2*p-2| ∨ 2*b < |2*p+2|) :
    |2*p| = 2*b ∨ |2*p| = 2*b+2 := by
  have h := threshold_location (2*p) (2*b) inside outside
  rw [abs_eq_max_neg] at h ⊢
  omega

theorem forced_credit (a b t : ℤ) (ht : 0 ≤ t) :
    min (a+t) b - min a b = min t (max 0 (b-a)) := by
  omega

theorem quadratic_cost (a b t : ℝ) (ht : 0 < t) :
    (a + b)/2 - (t + (a-b)^2/t)/4 ≤ min a b := by
  apply le_min
  · field_simp
    nlinarith [sq_nonneg (t + a - b)]
  · field_simp
    nlinarith [sq_nonneg (t - a + b)]

theorem cross_saving (a b : ℝ)
    (h : 0 < a + b) : a*b/(a+b) ≤ min a b := by
  have hq := quadratic_cost a b (a+b) h
  have he : (a + b)/2 - ((a+b) + (a-b)^2/(a+b))/4 = a*b/(a+b) := by
    field_simp
    ring
  rw [he] at hq
  exact hq

theorem row_sum (s : Finset ℕ) (a b t : ℕ → ℝ)
    (h : ∀ i ∈ s, 0 < t i) :
    (∑ i ∈ s, ((a i + b i)/2 - (t i + (a i-b i)^2/t i)/4)) ≤
    ∑ i ∈ s, min (a i) (b i) := by
  exact Finset.sum_le_sum fun i hi => quadratic_cost _ _ _ (h i hi)

end Dual19

#print axioms Dual19.transfer
#print axioms Dual19.safe_split
#print axioms Dual19.balanced
#print axioms Dual19.common_shift
#print axioms Dual19.global_lower
#print axioms Dual19.certificate
#print axioms Dual19.one_corner
#print axioms Dual19.threshold_location
#print axioms Dual19.even_cut
#print axioms Dual19.forced_credit
#print axioms Dual19.quadratic_cost
#print axioms Dual19.cross_saving
#print axioms Dual19.row_sum
