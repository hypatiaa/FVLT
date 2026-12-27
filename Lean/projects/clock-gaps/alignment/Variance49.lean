import Excess49
open Finset
namespace Variance49
theorem count_alone_fails :
    (15:ℤ)+8 > 2*(10+1) ∧ 15*(15-2*(10:ℤ))+8*(8-2*1) = -27 := by decide
variable {ι : Type} (s : Finset ι) (a b : ι → ℝ)
theorem net_floor :
    (∑ i ∈ s, b i) * ((∑ i ∈ s, b i) - 2*(∑ i ∈ s, a i)) -
      ((s.card:ℝ)*(∑ i ∈ s, a i ^ 2) - (∑ i ∈ s, a i)^2) ≤
      (s.card:ℝ)*∑ i ∈ s, b i*(b i-2*a i) := by
  have h := Excess49.sq_mass s (fun i => b i - a i)
  have e : (∑ i ∈ s, (b i-a i)^2) =
      (∑ i ∈ s, b i*(b i-2*a i)) + ∑ i ∈ s, a i^2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_sub_distrib, e] at h
  linarith
#print axioms count_alone_fails
#print axioms net_floor
end Variance49
