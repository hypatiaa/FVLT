import PrimeWalk
open Finset GramLift Pulse
namespace PrimeWalk
noncomputable section
variable (n : ℕ) {h : ℝ}

def shifted (t : ℝ) (d : ℕ) :=
  ∑ i ∈ band n 1, f (i+d) * remn n t (i-1)

theorem origin (hn : 1 ≤ n) (h : ℝ) : shifted n h 0 = -work n h := by
  unfold shifted work
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have a : n < i := by simpa [band] using (mem_Ioc.mp hi).1
  rw [Nat.add_zero,flip (show 1 < i by omega),neg_mul]

theorem variation (h : ℝ) : mass n (err n h) ≤ 2*(n:ℝ) := by
  have a : mass n f ≤ (n:ℝ) := by
    apply (sum_le_sum (s := band n 1) (fun i _ => GramLift.unit i)).trans
    simp only [band,Nat.div_one,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
    exact_mod_cast (show top n - n ≤ n by have := top_le n; omega)
  have b : mass n (err n h) ≤ mass n f + mass n (pulse n h) := by
    unfold mass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simpa [pulse] using abs_sub (f i) (pulse n h i)
  linarith [budget n h]

theorem move (hh : 0 < h) (d : ℕ) :
    shifted n h d ≤ shifted n h (d+1) + (2*n+h) := by
  let v := fun i => f (i+(d+1)) * remn n h i
  have t : ∑ i ∈ band n 1, (v i-v (i-1)) = v (top n) := by
    have a : n ≤ top n := Nat.le_sqrt.mpr (by nlinarith)
    simp only [band,Nat.div_one]
    rw [telescope v n (top n) a]
    simp [v,reset]
  have z : shifted n h d + v (top n) = shifted n h (d+1) +
      ∑ i ∈ band n 1, f (i+(d+1)) * err n h i := by
    unfold shifted
    rw [← t,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have a : n < i := by simpa [band] using (mem_Ioc.mp hi).1
    unfold v err
    rw [show i-1+(d+1)=i+d by omega]
    ring
  have w : ∑ i ∈ band n 1, f (i+(d+1)) * err n h i ≤ mass n (err n h) := by
    apply sum_le_sum
    intro i _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (GramLift.unit _)
  have e : |v (top n)| ≤ h := by
    unfold v
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (GramLift.unit _)).trans (bound n hh _).le
  linarith [variation n h,(abs_le.mp e).1]

theorem shifts (hh : 0 < h) (d : ℕ) :
    shifted n h 0 ≤ shifted n h d + d*(2*n+h) := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast
    linarith [move n hh d]

def short (J : ℕ) := ∑ i ∈ band n 1, |∑ d ∈ range J, f (i+d)|

theorem window (hn : 1 ≤ n) (hh : 0 < h) (J : ℕ) :
    J*((count n h:ℝ)*h^2) ≤ J*(n:ℝ) + 2*h*short n J + 2*J^2*(2*n+h) := by
  have a : ∑ _d ∈ range J, shifted n h 0 ≤
      ∑ d ∈ range J, (shifted n h d + (J:ℝ)*(2*n+h)) := by
    apply sum_le_sum
    intro d hd
    apply (shifts n hh d).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hd).le)
      (by positivity))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      origin n hn] at a
  have b : ∑ d ∈ range J, shifted n h d ≤ h * short n J := by
    unfold shifted short
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (bound n hh _).le (abs_nonneg _)
  have e : (count n h:ℝ)*h^2 ≤ n - 2*work n h := by
    linarith [account n h hn,count_le n h hh,diag_le n,sq_nonneg (remn n h (top n))]
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) J)]
end
#print axioms origin
#print axioms variation
#print axioms move
#print axioms shifts
#print axioms window
end PrimeWalk
