import TailBox
noncomputable section
namespace SignedCut.Scales
open RHConnections.ArithmeticFourierInversion RHConnections.ArithmeticFourierShortBlocks

def inc (f : ℕ → ℝ) (x h : ℕ) := f (x+h) - f x

theorem shift (x h i : ℕ) :
    |inc (S 1) x h| - 2*(i:ℝ) ≤ |inc (S 1) (x+i) h| := by
  have a := scalar_S_lipschitz 1 x (x+i) (by omega)
  have b := scalar_S_lipschitz 1 (x+h) (x+h+i) (by omega)
  rw [Nat.cast_add] at a b
  unfold inc
  rw [show x+i+h=x+h+i by omega]
  have u := le_abs_self (S 1 (x+h+i)-S 1 (x+i))
  have v := neg_le_abs (S 1 (x+h+i)-S 1 (x+i))
  rw [sub_le_iff_le_add, abs_le]
  constructor <;> linarith [le_abs_self (S 1 (x+i)-S 1 x),
    neg_le_abs (S 1 (x+i)-S 1 x),le_abs_self (S 1 (x+h+i)-S 1 (x+h)),
    neg_le_abs (S 1 (x+h+i)-S 1 (x+h))]

def remSq (v : ℝ) (i : ℕ) := (max 0 (v - 2*(i:ℝ)))^2

theorem rem_step (v : ℝ) (i : ℕ) :
    remSq v i - remSq v (i+1) ≤ 4*max 0 (v-2*(i:ℝ)) := by
  unfold remSq
  push_cast
  rcases le_total (v-2*(i:ℝ)) 0 with a|a
  · rw [max_eq_left a]
    nlinarith [sq_nonneg (max 0 (v-2*((i:ℝ)+1)))]
  rw [max_eq_right a]
  rcases le_total (v-2*((i:ℝ)+1)) 0 with b|b
  · rw [max_eq_left b]
    nlinarith
  rw [max_eq_right b]
  nlinarith

theorem aligned (x h : ℕ) :
    (inc (S 1) x h)^2 ≤ 4 * ∑ i ∈ Finset.range h, |inc (S 1) (x+i) h| := by
  let v := |inc (S 1) x h|
  have a : v ≤ (h:ℝ) := by
    simpa [v,inc] using scalar_S_lipschitz 1 x (x+h) (by omega)
  have start : remSq v 0 = (inc (S 1) x h)^2 := by simp [remSq,v,sq_abs]
  have stop : remSq v h = 0 := by
    rw [remSq,max_eq_left (by linarith [Nat.cast_nonneg (α:=ℝ) h])]
    norm_num
  have b (i : ℕ) : remSq v i - remSq v (i+1) ≤ 4 * |inc (S 1) (x+i) h| :=
    (rem_step v i).trans (by gcongr; exact max_le (abs_nonneg _) (shift x h i))
  have e := Finset.sum_le_sum (s:=Finset.range h) (fun i _ => b i)
  rw [Finset.sum_range_sub',start,stop,sub_zero,← Finset.mul_sum] at e
  exact e

theorem sibling (x h : ℕ) :
    |2*inc (S 1) x h * inc (S 1) (x+h) h| ≤
      4 * ∑ i ∈ Finset.range (h+h), |inc (S 1) (x+i) h| := by
  rw [Finset.sum_range_add]
  simp_rw [← Nat.add_assoc x h]
  rw [abs_le]
  constructor <;> nlinarith [aligned x h,aligned (x+h) h,
    sq_nonneg (inc (S 1) x h + inc (S 1) (x+h) h),
    sq_nonneg (inc (S 1) x h - inc (S 1) (x+h) h)]

end SignedCut.Scales
