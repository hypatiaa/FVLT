import PulseStrip
open Finset GramLift Pulse
namespace PrimeWalk
noncomputable section
variable (n : ℕ) (h : ℝ)

def parent (i : ℕ) : ℝ :=
  if 1 < i ∧ i.Coprime 6 then GramStrip.mu (i.minFac * 6) (i / i.minFac) else 0

theorem flip {i : ℕ} (hi : 1 < i) : f i = -parent i := by
  unfold parent
  by_cases hc : i.Coprime 6
  · rw [ite_eq_left ⟨hi,hc⟩]
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hd := Nat.minFac_dvd i
    have e := GramStrip.primeFlip hp (hc.of_dvd_left hd) (i / i.minFac)
    rw [Nat.div_mul_cancel hd] at e
    exact e
  · simp [hc,f]

def work := ∑ i ∈ band n 1, parent i * remn n h (i-1)
def diag := ∑ i ∈ band n 1, (f i)^2
def energy := ∑ i ∈ band n 1, (pulse n h i)^2

theorem single {i : ℕ} (hi : n < i) :
    (pulse n h i)^2 + ((remn n h i)^2 - (remn n h (i-1))^2) =
      (f i)^2 + 2*f i*remn n h (i-1) := by
  cases i with
  | zero => omega
  | succ i =>
    unfold pulse err
    rw [Nat.add_sub_cancel,remn]
    split <;> ring

theorem account (hn : 1 ≤ n) :
    energy n h + (remn n h (top n))^2 = diag n - 2*work n h := by
  have a : n ≤ top n := Nat.le_sqrt.mpr (by nlinarith)
  have e : ∑ i ∈ band n 1, ((pulse n h i)^2 + ((remn n h i)^2 - (remn n h (i-1))^2)) =
      ∑ i ∈ band n 1, ((f i)^2 - 2*(parent i * remn n h (i-1))) := by
    apply sum_congr rfl
    intro i hmem
    have t : n < i := by simpa [band] using (mem_Ioc.mp hmem).1
    rw [single n h t,flip (show 1 < i by omega)]
    ring
  rw [sum_add_distrib] at e
  conv_rhs at e => rw [sum_sub_distrib,← mul_sum]
  unfold energy diag work
  simp only [band,Nat.div_one] at *
  rw [telescope (fun i => (remn n h i)^2) n (top n) a,reset] at e
  simpa using e

theorem count_le (hh : 0 < h) : (count n h:ℝ)*h^2 ≤ energy n h := by
  unfold count energy
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun i => pulse n h i ≠ 0) (band n 1)) (fun i _ _ => sq_nonneg (pulse n h i)))
  apply sum_le_sum
  intro i hi
  have d := (step n h i (by simpa [band] using (mem_Ioc.mp (mem_filter.mp hi).1).1)).2 (mem_filter.mp hi).2
  simpa using pow_le_pow_left₀ hh.le d 2

theorem diag_le : diag n ≤ n := by
  unfold diag
  have e (i : ℕ) : (f i)^2 ≤ 1 := by nlinarith [abs_le.mp (GramLift.unit i) |>.1,abs_le.mp (GramLift.unit i) |>.2]
  apply (sum_le_sum (s:=band n 1) (fun i _ => e i)).trans
  simp only [band,Nat.div_one,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  exact_mod_cast (show top n - n ≤ n by have := top_le n; omega)

theorem sufficient (hn : 1 ≤ n) (hh : 0 < h) {C : ℝ} (hw : -C*n ≤ work n h) :
    (count n h:ℝ)*h^2 ≤ (1+2*C)*n := by
  linarith [account n h hn,count_le n h hh,diag_le n,sq_nonneg (remn n h (top n))]
end
#print axioms flip
#print axioms single
#print axioms account
#print axioms count_le
#print axioms diag_le
#print axioms sufficient
end PrimeWalk
