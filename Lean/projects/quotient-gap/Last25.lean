import Mathlib

namespace Last25

theorem robust (p z : ℤ) (unit : |z| = 1) :
    (18 ≤ |p| ∧ |p| ≤ 31 → 16 < |p+z| ∧ |p+z| ≤ 32) ∧
    (32 < |p+z| ∧ |p+z| ≤ 64 → 32 ≤ |p| ∧ |p| ≤ 65) := by
  simp only [abs_eq_max_neg] at *
  omega

theorem attainable (p : ℤ) :
    ∃ z : ℤ, |z| = 1 ∧
    ((16 < |p+z| ∧ |p+z| ≤ 32) ↔ (18 ≤ |p| ∧ |p| ≤ 31)) ∧
    ((32 < |p+z| ∧ |p+z| ≤ 64) ↔ (32 ≤ |p| ∧ |p| ≤ 65)) := by
  by_cases h : (16 < |p+1| ∧ |p+1| ≤ 32 ↔ 18 ≤ |p| ∧ |p| ≤ 31) ∧
    (32 < |p+1| ∧ |p+1| ≤ 64 ↔ 32 ≤ |p| ∧ |p| ≤ 65)
  · exact ⟨1, by decide, h⟩
  · refine ⟨-1, by decide, ?_⟩
    simp only [abs_eq_max_neg] at *
    omega

theorem row_bound (s : Finset ℕ) (p z : ℕ → ℤ)
    (unit : ∀ i ∈ s, |z i| = 1) :
    (((s.filter fun i => 18 ≤ |p i| ∧ |p i| ≤ 31).card : ℤ)^2 -
      4*((s.filter fun i => 32 ≤ |p i| ∧ |p i| ≤ 65).card : ℤ)^2) ≤
    (((s.filter fun i => 16 < |p i+z i| ∧ |p i+z i| ≤ 32).card : ℤ)^2 -
      4*((s.filter fun i => 32 < |p i+z i| ∧ |p i+z i| ≤ 64).card : ℤ)^2) := by
  have hs : (s.filter fun i => 18 ≤ |p i| ∧ |p i| ≤ 31) ⊆
      (s.filter fun i => 16 < |p i+z i| ∧ |p i+z i| ≤ 32) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, (robust _ _ (unit i hi.1)).1 hi.2⟩
  have ht : (s.filter fun i => 32 < |p i+z i| ∧ |p i+z i| ≤ 64) ⊆
      (s.filter fun i => 32 ≤ |p i| ∧ |p i| ≤ 65) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, (robust _ _ (unit i hi.1)).2 hi.2⟩
  apply sub_le_sub
  · gcongr ?_ ^ 2
    exact_mod_cast Finset.card_le_card hs
  · gcongr 4 * ?_ ^ 2
    exact_mod_cast Finset.card_le_card ht

theorem residual (a b r : ℕ) (cover : 2*b ≤ a+r) :
    4*b^2 ≤ a^2 + 2*a*r + r^2 := by
  nlinarith

theorem gain (g p f a b : ℤ) (more : g ≤ a) (less : b ≤ p) (fixed : f ≤ b) :
    g^2 - 4*p^2 + (2*g+1)*(a-g) + 4*(p+f)*(p-b) ≤ a^2 - 4*b^2 := by
  have h : (a-g) = 0 ∨ 1 ≤ a-g := by omega
  have t : 0 ≤ (a-g)*(a-g-1) := by
    rcases h with h|h
    · rw [h]; simp
    · exact mul_nonneg (by omega) (by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr less) (sub_nonneg.mpr fixed)]

theorem shared (s : Finset ℕ) (u v : ℕ → ℤ) (sign : ℕ → Bool) :
    ∑ e ∈ s, min (u e) (v e) ≤
    ∑ e ∈ s, (if sign e then u e else v e) := by
  apply Finset.sum_le_sum
  intro e _
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

end Last25

#print axioms Last25.robust
#print axioms Last25.attainable
#print axioms Last25.row_bound
#print axioms Last25.residual
#print axioms Last25.gain
#print axioms Last25.shared

