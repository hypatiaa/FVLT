import GramLift
open Finset GramLift
namespace Pulse
noncomputable section

def remn (n : ℕ) (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 =>
    let z := remn n h k + f (k+1)
    if k+1 ≤ n ∨ h ≤ |z| then 0 else z

def err (n : ℕ) (h : ℝ) (k : ℕ) := remn n h k - remn n h (k-1)
def pulse (n : ℕ) (h : ℝ) (k : ℕ) := f k - err n h k
def mass (n : ℕ) (g : ℕ → ℝ) := ∑ i ∈ band n 1, |g i|
def Q (n : ℕ) (g v : ℕ → ℝ) := ∑ j ∈ band n 1, g j *
  ∑ i ∈ band n 1, (v i + if strip n 1 1 j i then v i else 0)

variable (n : ℕ) {h : ℝ}
theorem bound (hh : 0 < h) (k : ℕ) : |remn n h k| < h := by
  cases k with
  | zero => simpa [remn]
  | succ k =>
    rw [remn]
    split
    · simpa
    · rename_i e
      exact lt_of_not_ge (fun t => e (Or.inr t))

theorem reset (h : ℝ) : remn n h n = 0 := by
  cases n <;> simp [remn]

theorem step (h : ℝ) (k : ℕ) (hk : n < k) :
    |pulse n h k| + |remn n h k| ≤ |remn n h (k-1)| + |f k| ∧
    (pulse n h k ≠ 0 → h ≤ |pulse n h k|) := by
  cases k with
  | zero => omega
  | succ k =>
    unfold pulse err
    rw [Nat.add_sub_cancel,remn]
    dsimp
    split
    · rename_i e
      rw [zero_sub,sub_neg_eq_add,add_comm (f _),abs_zero,add_zero]
      exact ⟨abs_add_le _ _,fun _ => e.resolve_left (not_le.mpr hk)⟩
    · simp [abs_add_le]

theorem telescope (r : ℕ → ℝ) (l u : ℕ) (hl : l ≤ u) :
    ∑ i ∈ Ioc l u, (r i - r (i-1)) = r u - r l := by
  induction u, hl using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    rw [show Ioc l (u+1) = insert (u+1) (Ioc l u) by ext; simp; omega,
      sum_insert (by simp),ih,Nat.add_sub_cancel]
    ring

theorem budget (h : ℝ) : mass n (pulse n h) ≤ mass n f := by
  unfold mass band
  simp only [Nat.div_one]
  by_cases hn : n ≤ top n
  · have g : ∑ i ∈ Ioc n (top n), (|pulse n h i| +
        (|remn n h i| - |remn n h (i-1)|)) ≤ ∑ i ∈ Ioc n (top n), |f i| := by
      apply sum_le_sum
      intro i hi
      linarith [(step n h i (mem_Ioc.mp hi).1).1]
    rw [sum_add_distrib,telescope (fun i => |remn n h i|) n (top n) hn,reset,abs_zero] at g
    linarith [abs_nonneg (remn n h (top n))]
  · simp [Ioc_eq_empty_of_le (by omega : top n ≤ n)]

theorem small (hh : 0 < h) (l u : ℕ) :
    |∑ i ∈ Ioc l u, err n h i| ≤ 2*h := by
  by_cases hl : l ≤ u
  · unfold err
    rw [telescope _ _ _ hl]
    linarith [abs_sub (remn n h u) (remn n h l),bound n hh u,bound n hh l]
  · simp [Ioc_eq_empty_of_le (by omega : u ≤ l),hh.le]

theorem cross (hh : 0 < h) (g : ℕ → ℝ) :
    |Q n g (err n h)| ≤ mass n g * (4*h) := by
  unfold Q mass
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [abs_mul,sum_add_distrib,← sum_filter,segment n 1 1 j (by decide) (by decide)
    (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hj).1)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [show 4*h = 2*h+2*h by ring]
  exact add_le_add (small n hh _ _) (small n hh _ _)

theorem symm (g v : ℕ → ℝ) : Q n g v = Q n v g := by
  unfold Q
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [show strip n 1 1 j i = strip n 1 1 i j by
    unfold strip; rw [show 2*(i*1)*(j*1) = 2*(j*1)*(i*1) by ring]]
  split <;> ring

theorem splitQ (h : ℝ) (g : ℕ → ℝ) :
    Q n f g = Q n (pulse n h) g + Q n (err n h) g := by
  unfold Q pulse
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem exactChange (h : ℝ) :
    H n 1 1 - Q n (pulse n h) (pulse n h) =
      Q n f (err n h) + Q n (pulse n h) (err n h) := by
  change Q n f f - _ = _
  rw [splitQ n h f,symm n (err n h) f,symm n (pulse n h) f,
      splitQ n h (pulse n h),symm n (err n h) (pulse n h)]
  ring

theorem interference (h : ℝ) :
    H n 1 1 - Q n (pulse n h) (pulse n h) =
      2*Q n (pulse n h) (err n h) + Q n (err n h) (err n h) := by
  rw [exactChange,splitQ n h (err n h)]
  ring

theorem sparse (h : ℝ) :
    (((band n 1).filter fun i => pulse n h i ≠ 0).card:ℝ)*h ≤ mass n f := by
  apply le_trans _ (budget n h)
  unfold mass
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => pulse n h i ≠ 0) (band n 1)) (fun i _ _ => abs_nonneg (pulse n h i)))
  apply sum_le_sum
  intro i hi
  exact (step n h i (by simpa [band] using (mem_Ioc.mp (mem_filter.mp hi).1).1)).2 (mem_filter.mp hi).2

theorem transfer (hh : 0 < h) :
    |H n 1 1 - Q n (pulse n h) (pulse n h)| ≤ 8*h*mass n f := by
  rw [exactChange]
  apply (abs_add_le _ _).trans
  have e := (cross n hh (pulse n h)).trans
    (mul_le_mul_of_nonneg_right (budget n h) (by positivity))
  linarith [cross n hh f]

theorem uniform (hh : 0 < h) :
    |H n 1 1 - Q n (pulse n h) (pulse n h)| ≤ 8*h*n := by
  apply (transfer n hh).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_sum (s := band n 1) (fun i _ => GramLift.unit i)).trans
  simp only [band,Nat.div_one,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  exact_mod_cast (show top n - n ≤ n by have := top_le n; omega)
end
#print axioms bound
#print axioms reset
#print axioms step
#print axioms telescope
#print axioms budget
#print axioms small
#print axioms cross
#print axioms symm
#print axioms splitQ
#print axioms exactChange
#print axioms interference
#print axioms sparse
#print axioms transfer
#print axioms uniform
end Pulse
