import Shift
open Finset
namespace Shift
def crossing (p t a : ℕ) : Prop := ¬ (p ∣ a ↔ p ∣ a+t)
open scoped Classical in
theorem cut (s : Finset ℕ) (t p : ℕ) (w : ℕ → ℤ) :
    corr s t (flip p w) =
    corr s t w - 2 * corr (s.filter (crossing p t)) t w := by
  unfold corr
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ha : p ∣ a <;> by_cases hb : p ∣ a+t <;>
    simp [flip, crossing, ha, hb] <;> ring
#print axioms cut
end Shift
