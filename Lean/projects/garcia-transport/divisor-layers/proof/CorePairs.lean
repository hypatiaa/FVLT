import Cores
namespace AtlasPairs.SupercharUnconditional.FixedHeight.CorePairs
open Finset
noncomputable section

def excess (u v x y : ℝ) := u*x+v*y - ((u*x+v*y)+(u*y+v*x))/2

theorem swap_identity (u v x y : ℝ) :
    excess u v x y = (u-v)*(x-y)/2 := by unfold excess; ring

theorem swap_gain (u v x y : ℝ) :
    excess u v x y < 0 ↔ (u-v)*(x-y) < 0 := by
  rw [swap_identity]
  constructor <;> intro h <;> linarith

theorem adjacent_price (d : ℕ) {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (u v : ℝ) :
    |excess u v (Sweep.core d b) (Sweep.core d c)| ≤
      |u-v| * (3 * |(b:ℝ)-c| / max (c:ℝ) b) / 2 := by
  rw [swap_identity,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Sweep.drift d hc hb) (abs_nonneg _)) (by norm_num)

theorem paired (s : Finset ℕ) (u v x y : ℕ → ℝ) :
    (∑ i ∈ s, (u i*x i + v i*y i)) =
      (∑ i ∈ s, (u i+v i)*(x i+y i)/2) +
      ∑ i ∈ s, (u i-v i)*(x i-y i)/2 := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end AtlasPairs.SupercharUnconditional.FixedHeight.CorePairs
