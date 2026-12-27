import Rect43
open Finset
namespace Excess49
variable {ι : Type} (s : Finset ι)
theorem sq_mass (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa using (sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f)
theorem excess (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (d : ℝ) (hd : 0 ≤ d)
    (gap : d ≤ ∑ i ∈ s, (b i - 2*a i)) :
    d^2 ≤ (s.card : ℝ) * ∑ i ∈ s, max (b i * (b i - 2*a i)) 0 := by
  let f := fun i => max (b i - 2*a i) 0
  have h : d ≤ ∑ i ∈ s, f i := gap.trans (sum_le_sum fun i _ => le_max_left _ _)
  refine (pow_le_pow_left₀ hd h 2).trans ((sq_mass s f).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i hi
  dsimp [f]
  rcases le_total 0 (b i - 2*a i) with k|k
  · rw [max_eq_left k]
    exact le_max_of_le_left (by nlinarith [mul_nonneg (ha i hi) k])
  · rw [max_eq_right k, zero_pow (by decide : 2 ≠ 0)]
    exact le_max_right _ _
theorem residual (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (d : ℝ) (hd : 0 ≤ d)
    (gap : d ≤ ∑ i ∈ s, (b i - 2*a i)) :
    (d + ∑ i ∈ s, a i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (b i - a i)^2 := by
  apply le_trans _ (sq_mass s (fun i => b i - a i))
  apply pow_le_pow_left₀ (add_nonneg hd (sum_nonneg ha))
  rw [sum_sub_distrib, ← mul_sum] at gap
  rw [sum_sub_distrib]
  linarith
#print axioms excess
#print axioms residual
end Excess49
