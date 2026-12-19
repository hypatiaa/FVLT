import ScaleChannels
noncomputable section
namespace SignedCut.Scales
open RHConnections.ArithmeticFourierInversion RHConnections.ArithmeticFourierShortBlocks

theorem gap_bounds {r : ℕ} (hr : 0 < r) (x h : ℕ) :
    x/r + h/r ≤ (x+h)/r ∧ (x+h)/r ≤ x/r + h/r + 1 := by
  have l := Nat.div_mul_le_self x r
  have k := Nat.div_mul_le_self h r
  have a := (Nat.div_lt_iff_lt_mul hr).mp (show x/r < x/r+1 by omega)
  have b := (Nat.div_lt_iff_lt_mul hr).mp (show h/r < h/r+1 by omega)
  rw [Nat.add_mul,one_mul] at a b
  constructor
  · rw [Nat.le_div_iff_mul_le hr,Nat.add_mul]
    omega
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hr).mpr
    change x+h < (x/r+h/r+1+1)*r
    simp only [Nat.add_mul,one_mul]
    omega

theorem no_pair {r h : ℕ} (hr : 0 < r) (wide : h+h ≤ r) (x : ℕ) :
    inc (lane r) x h * inc (lane r) (x+h) h = 0 := by
  by_cases e : x/r = (x+h)/r
  · simp [inc,lane,e]
  have f := Nat.div_le_div_right (show x ≤ x+h by omega) (c:=r)
  have g := Nat.div_le_div_right (show x+h ≤ x+h+h by omega) (c:=r)
  have u : (x+h+h)/r ≤ x/r+1 := by
    calc
      _ ≤ (x+r)/r := Nat.div_le_div_right (by omega)
      _ = _ := Nat.add_div_right x hr
  have a : (x+h+h)/r = (x+h)/r := by omega
  simp only [inc,lane,a,sub_self,mul_zero]

def slideSum (x h : ℕ) := ∑ i ∈ Finset.range h, |inc (S 1) (x+i) h|

theorem lane_slide {r : ℕ} (hr : 0 < r) (x h : ℕ) :
    (inc (lane r) x h)^2 ≤ 8*slideSum (x/r) (h/r) + 2 := by
  obtain ⟨a,b⟩ := gap_bounds hr x h
  have err := scalar_S_lipschitz 1 _ _ a
  have u : (↑((x+h)/r):ℝ) ≤ ↑(x/r + h/r : ℕ) + (1:ℝ) := by exact_mod_cast b
  have e : |inc (lane r) x h - inc (S 1) (x/r) (h/r)| ≤ 1 := by
    unfold inc lane
    rw [sub_sub_sub_cancel_right]
    linarith
  have t := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at t
  have d := aligned (x/r) (h/r)
  unfold slideSum
  nlinarith [sq_nonneg (inc (lane r) x h - 2 * inc (S 1) (x/r) (h/r))]

theorem disjoint_slide {r : ℕ} (hr : 0 < r) (x h count : ℕ) :
    ∑ t ∈ Finset.range count, (inc (lane r) (x+t*h) h)^2 ≤
      8 * (∑ i ∈ Finset.Ico (x/r) ((x+count*h)/r), |inc (S 1) i (h/r)|) + 2*count := by
  induction count with
  | zero => simp
  | succ n ih =>
    let y := x+n*h
    have a : x/r ≤ y/r := Nat.div_le_div_right (by unfold y; omega)
    have b := (gap_bounds hr y h).1
    have t : slideSum (y/r) (h/r) ≤ ∑ i ∈ Finset.Ico (y/r) ((y+h)/r), |inc (S 1) i (h/r)| := by
      unfold slideSum
      have e := Finset.sum_Ico_eq_sum_range (f:=fun i => |inc (S 1) i (h/r)|) (m:=y/r) (n:=y/r+h/r)
      rw [Nat.add_sub_cancel_left] at e
      rw [← e]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl b)
        (fun _ _ _ => abs_nonneg _)
    rw [Finset.sum_range_succ,Nat.succ_mul,← Nat.add_assoc x,Nat.cast_succ,
        ← Finset.sum_Ico_consecutive _ a (Nat.div_le_div_right (Nat.le_add_right y h))]
    unfold y at *
    linarith [lane_slide hr (x+n*h) h]
end SignedCut.Scales
