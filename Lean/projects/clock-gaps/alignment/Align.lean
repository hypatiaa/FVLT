import Mask
open Finset ArithmeticFunction Actual Trim39 Mask40
open scoped Classical
namespace Align41

theorem exactCross (s : Finset ℕ) (L g t : ℕ) :
    let r := s.filter (fun u => eligible (6*g) u (u+t))
    let b := r.filter (fun u => g*u/L = g*(u+t)/L)
    A b t + D b t +
      (∑ u ∈ s with g*u/L ≠ g*(u+t)/L, w (6*g*t) u * w (6*g) (u+t)) =
      ∑ u ∈ s, w (6*g*t) u * w (6*g) (u+t) := by
  intro r b
  let P := fun u => g*u/L = g*(u+t)/L
  let f := fun u => w (6*g*t) u * w (6*g) (u+t)
  rw [Actual.identity]
  refine Eq.trans ?_ (sum_filter_add_sum_filter_not s P f)
  congr 1
  unfold b r
  rw [filter_filter, sum_filter, sum_filter]
  apply sum_congr rfl
  intro u _
  unfold P f
  rw [← Mask40.pair]
  split_ifs <;> first | rfl | tauto

#print axioms exactCross
end Align41
