import Incidence26
open Finset Disp23 Disp24
namespace Disp26
noncomputable def smallEnergy (X H D : ℕ) := ∑ r ∈ shifts H, (low X r D:ℝ)^2
theorem twoWays (X H D K : ℕ) (hh : 0 < H) (hd : 0 < D) (hb : D ≤ 2*H)
    (hk : ∀ r ∈ shifts H, r.divisors.card ≤ K) :
    (energy X H 1:ℝ) ≤ 2*smallEnergy X H D + 2*((K:ℝ)*(2*H*(X:ℝ)^2/D^2)) ∧
    smallEnergy X H D ≤ 2*(energy X H 1:ℝ) + 2*((K:ℝ)*(2*H*(X:ℝ)^2/D^2)) := by
  have b := errorBound X H D K hh hd hb hk
  unfold energy smallEnergy
  push_cast
  constructor
  · refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤2)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    rw [exactSplit X r D (hh.trans_le (mem_Ico.mp (mem_filter.mp hr).1).1)]
    push_cast
    nlinarith [sq_nonneg ((low X r D : ℝ)-high X r D)]
  · refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤2)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    rw [exactSplit X r D (hh.trans_le (mem_Ico.mp (mem_filter.mp hr).1).1)]
    push_cast
    nlinarith [sq_nonneg ((low X r D : ℝ)+2*high X r D)]
theorem overlap (X H D K : ℕ) (hh : 0 < H) (hd : 0 < D) (hb : D ≤ 2*H)
    (hk : ∀ r ∈ shifts H, r.divisors.card ≤ K) (fit : K*H ≤ D^2) :
    (energy X H 1:ℝ) ≤ 2*smallEnergy X H D + 4*(X:ℝ)^2 ∧
    smallEnergy X H D ≤ 2*(energy X H 1:ℝ) + 4*(X:ℝ)^2 := by
  have e : (K:ℝ)*(2*H*(X:ℝ)^2/D^2) ≤ 2*(X:ℝ)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<(D:ℝ)^2)]
    have p : (K:ℝ)*H ≤ (D:ℝ)^2 := by exact_mod_cast fit
    nlinarith [mul_le_mul_of_nonneg_right p (sq_nonneg (X:ℝ))]
  obtain ⟨a,b⟩ := twoWays X H D K hh hd hb hk
  constructor <;> linarith
#print axioms twoWays
#print axioms overlap
end Disp26
