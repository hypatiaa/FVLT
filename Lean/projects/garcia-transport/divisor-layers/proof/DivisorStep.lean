import GarciaFixedHeightRefinement
namespace AtlasPairs.SupercharUnconditional.FixedHeight
open Finset
noncomputable section

def total (n : ℕ) : ℝ := 1/2 + pairCoefficient n / density 6

theorem expand (n : ℕ) (hn : 1 ≤ n) :
    total n = ∑ e ∈ Icc 1 n, layerReal n e := by
  unfold total
  rw [pairCoefficient_discrete_square_identity n hn, sum_filter]
  rfl

theorem unchanged (n e : ℕ) (he : 0 < e) (hd : ¬ e ∣ n+1) :
    layerReal (n+1) e = layerReal n e := by
  have h : (n+1)/e = n/e := by
    apply le_antisymm _ (Nat.div_le_div_right (Nat.le_succ n))
    apply (Nat.le_div_iff_mul_le he).mpr
    have hs := Nat.div_mul_le_self (n+1) e
    have hne : (n+1)/e * e ≠ n+1 := fun eq => hd ⟨(n+1)/e, by rw [mul_comm,eq]⟩
    exact Nat.le_of_lt_succ (lt_of_le_of_ne hs hne)
  simp only [layerReal,dyadicWeightSum,h]

theorem divisor_step (n : ℕ) (hn : 1 ≤ n) :
    total (n+1) - total n =
    (∑ e ∈ (Icc 1 n).filter (fun e => e ∣ n+1),
       (layerReal (n+1) e - layerReal n e)) + layerReal (n+1) (n+1) := by
  rw [expand n hn, expand (n+1) (by omega), sum_Icc_succ_top (by omega : 1 ≤ n+1),
    add_sub_right_comm, ← sum_sub_distrib, sum_filter]
  congr 1
  apply sum_congr rfl
  intro e he
  split
  · rfl
  · rename_i hd
    rw [unchanged n e (mem_Icc.mp he).1 hd,sub_self]

end
end AtlasPairs.SupercharUnconditional.FixedHeight

