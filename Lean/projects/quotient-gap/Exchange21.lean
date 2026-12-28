import Mathlib

namespace Exchange21

theorem threshold_change (l m h L M H a b c : ℤ)
    (x : L-l = a) (y : M-m = b) (z : H-h = c) :
    (L-M)^2 - 4*(M-H)^2 - ((l-m)^2 - 4*(m-h)^2) =
      (a-b)*(2*(l-m)+a-b) - 4*(b-c)*(2*(m-h)+b-c) := by
  have p : L = l+a := by omega
  have q : M = m+b := by omega
  have r : H = h+c := by omega
  rw [p,q,r]
  ring

theorem two_rows (u v a b : ℤ) :
    (u-1)^2 - 4*v^2 + ((a+1)^2 - 4*(b-1)^2) -
      (u^2 - 4*v^2 + (a^2 - 4*b^2)) =
    2*(a + 4*b - 1 - u) := by ring

theorem exact_compensation (u v a b : ℤ) :
    (u-1)^2 - 4*v^2 + ((a+1)^2 - 4*(b-1)^2) =
      u^2 - 4*v^2 + (a^2 - 4*b^2) ↔ u = a + 4*b - 1 := by
  have t := two_rows u v a b
  omega

theorem disjoint_charge (s t : Finset ℕ) (f : ℕ → ℕ) (loss gain : ℕ → ℤ)
    (maps : ∀ i ∈ s, f i ∈ t) (once : Set.InjOn f (s : Set ℕ))
    (pays : ∀ i ∈ s, loss i ≤ gain (f i)) (nonneg : ∀ j ∈ t, 0 ≤ gain j) :
    ∑ i ∈ s, loss i ≤ ∑ j ∈ t, gain j := by
  have sub : s.image f ⊆ t := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact maps i hi
  calc
    _ ≤ ∑ i ∈ s, gain (f i) := Finset.sum_le_sum pays
    _ = ∑ j ∈ s.image f, gain j := (Finset.sum_image once).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun i hi _ => nonneg i hi

end Exchange21

#print axioms Exchange21.threshold_change
#print axioms Exchange21.two_rows
#print axioms Exchange21.exact_compensation
#print axioms Exchange21.disjoint_charge
