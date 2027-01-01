import PrimeWindow
open Finset GramLift Pulse
namespace PrimeWalk
noncomputable section
def moment (n J : ℕ) :=
  ∑ i ∈ band n 1, (∑ d ∈ range J, f (i+d))^2

theorem mean (n J : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (hm : moment n J ≤ n*B^2) : short n J ≤ n*B := by
  let s := fun i => |∑ d ∈ range J, f (i+d)|
  have he := Finset.sum_mul_sq_le_sq_mul_sq (band n 1) (fun _ => (1:ℝ)) s
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,s,sq_abs] at he
  have hc : ((band n 1).card:ℝ) ≤ n := by
    simp only [band,Nat.div_one,Nat.card_Ioc]
    exact_mod_cast (show top n - n ≤ n by have := top_le n; omega)
  have b : (short n J)^2 ≤ (n*B)^2 := by
    apply he.trans
    rw [mul_pow, sq (n:ℝ),mul_assoc]
    exact mul_le_mul hc hm (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  exact le_of_sq_le_sq b (by positivity)

theorem gain (n J : ℕ) {h ρ : ℝ}
    (hn : 1 ≤ n) (hj : 0 < J) (hh : 0 < h) (hs : h ≤ n)
    (hr : 0 ≤ ρ) (hjh : (J:ℝ) ≤ h*ρ)
    (hm : moment n J ≤ n*((J:ℝ)*ρ)^2) :
    (count n h:ℝ)*h^2 ≤ 9*n*h*ρ := by
  have e := window n hn hh J
  have t := mean n J (show 0 ≤ (J:ℝ)*ρ by positivity) hm
  have j1 : (1:ℝ) ≤ J := by exact_mod_cast hj
  have a : (J:ℝ)*(n:ℝ) ≤ J*(n:ℝ)*(h*ρ) :=
    le_mul_of_one_le_right (by positivity) (j1.trans hjh)
  have b : (J:ℝ)*(2*n+h) ≤ (h*ρ)*(3*n) :=
    mul_le_mul hjh (by linarith) (by positivity) (by positivity)
  apply (mul_le_mul_iff_right₀ (show 0 < (J:ℝ) by positivity)).mp
  linarith [mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2*J by positivity),
    mul_le_mul_of_nonneg_left t hh.le]

theorem hits (n J : ℕ) {h ρ : ℝ}
    (hn : 1 ≤ n) (hj : 0 < J) (hh : 0 < h) (hs : h ≤ n)
    (hr : 0 ≤ ρ) (hjh : (J:ℝ) ≤ h*ρ)
    (hm : moment n J ≤ n*((J:ℝ)*ρ)^2) :
    (count n h:ℝ) ≤ 9*n*ρ/h := by
  rw [le_div_iff₀ hh]
  apply (mul_le_mul_iff_right₀ hh).mp
  linarith [gain n J hn hj hh hs hr hjh hm]
end
#print axioms mean
#print axioms gain
#print axioms hits
end PrimeWalk
