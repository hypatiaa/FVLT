import Mathlib
open Finset
namespace PrimeDilate

theorem mask (x y H d : ℝ) (hd : 0 < d) :
    (y < d*x ∧ d*x ≤ y+H) ↔ (y/d < x ∧ x ≤ y/d + H/d) := by
  rw [← add_div, div_lt_iff₀ hd, le_div_iff₀ hd, mul_comm x d]

theorem width (X H d : ℝ) (hd : 1 ≤ d) (h : H^3 ≤ X^2) :
    (H/d)^3 ≤ (X/d)^2 := by
  have d0 : 0 < d := by linarith
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ X^2*d^2 := mul_le_mul_of_nonneg_right h (sq_nonneg d)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ X^2*d^2 by positivity)]

theorem telescope (n : ℕ) (S G : ℕ → ℝ)
    (h : ∀ i < n, S i = G i - G (i+1)) :
    ∑ i ∈ range n, S i = G 0 - G n := by
  rw [sum_congr rfl (show ∀ i ∈ range n, S i = G i - G (i+1) from
    fun i hi => h i (mem_range.mp hi))]
  exact sum_range_sub' G n

theorem expand (T P U D Q A b : ℝ)
    (q : Q=T^4-6*P*T^2+3*P^2+8*U*T-6*D)
    (a : A=6*(P*T^2-P^2-2*U*T+2*D)) :
    T^4-(Q+(1-b)*A)=6*b*P*T^2+(3-6*b)*P^2+(4-12*b)*U*T+(12*b-6)*D := by
  rw [q,a]
  ring

theorem large (r z : ℝ) (h : r ≤ 2/9) (hz : z ≤ r) :
    6*(4/5)*z + (3-6*(4/5))*r^2 ≤ 44/45 := by
  nlinarith [sq_nonneg (r-2/9)]

theorem short (r z : ℝ) (h : r ≤ 9/50) (hz : z ≤ r) :
    6*z-3*r^2 ≤ 2457/2500 := by
  nlinarith [sq_nonneg (r-9/50)]

theorem barrier : 6*(2/9:ℝ)-3*(2/9)^2=32/27 ∧ (1:ℝ)<32/27 := by norm_num

theorem margin (r z b : ℝ) (h : r ≤ 2/9) (hz : z ≤ r)
    (hb : 1/2 ≤ b) (e : 1 ≤ 6*b*z+(3-6*b)*r^2) : 23/28 ≤ b := by
  have t : 6*b*z+(3-6*b)*r^2 ≤ 6*b*(2/9)+(3-6*b)*(2/9)^2 := by
    have a : 0 ≤ 6*b-3 := by linarith
    have c : 0 ≤ 6*b-2*(2/9)*(6*b-3) := by linarith
    nlinarith [mul_nonneg a (sq_nonneg (r-2/9)),
      mul_nonneg c (sub_nonneg.mpr h), mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hz)]
  linarith

theorem shortWidth (X H d : ℝ) (hd : 1 ≤ d) (h : H^5 ≤ X^3) (hx : 0 ≤ X) :
    (H/d)^5 ≤ (X/d)^3 := by
  have d0 : 0 < d := by linarith
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ X^3*d^3 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ d^2 by nlinarith) (show 0 ≤ X^3*d^3 by positivity)]

theorem beta : (2/3:ℝ)^2 * (1/(1+1/6)-1/(2+1/6)) = 16/91 := by norm_num

theorem logGain (r z : ℝ) (h : r ≤ 16/91) (hz : z ≤ r) :
    6*z-3*r^2 ≤ 7968/8281 := by
  nlinarith [sq_nonneg (r-16/91)]

open Filter Topology
theorem obstruction (r z e : ℕ → ℝ) (R Z b : ℝ)
    (hr : Tendsto r atTop (𝓝 R)) (hz : Tendsto z atTop (𝓝 Z))
    (he : Tendsto e atTop (𝓝 0))
    (ledger : ∀ᶠ i in atTop, 1 ≤ 6*b*z i+(3-6*b)*(r i)^2+e i) :
    1 ≤ 6*b*Z+(3-6*b)*R^2 := by
  have h := ge_of_tendsto (((hz.const_mul (6*b)).add ((hr.pow 2).const_mul (3-6*b))).add he) ledger
  simpa using h

theorem exclude (r z : ℕ → ℝ) (R Z : ℝ) (hr : Tendsto r atTop (𝓝 R))
    (hz : Tendsto z atTop (𝓝 Z)) (h : R ≤ 2/9) (k : Z ≤ R)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    ¬ (∀ᶠ i in atTop, 1 ≤ 6*(4/5)*z i+(3-6*(4/5))*(r i)^2+e i) := by
  intro ledger
  have a := obstruction r z e R Z (4/5) hr hz he ledger
  linarith [large R Z h k]

theorem slice (T P V U Uv D Dv Q A : ℝ)
    (q : Q=T^4-6*(P+V)*T^2+3*(P+V)^2+8*U*T-6*D)
    (a : A=6*(V*T^2-V*(P+V)-2*Uv*T+2*Dv)) :
    T^4-(Q+A)=6*P*T^2-3*P^2+3*V^2+(12*Uv-8*U)*T+6*D-12*Dv := by
  rw [q,a]
  ring

theorem thin (r z v : ℝ) (h : r ≤ 9/50) (hz : z ≤ r)
    (hv : 0 ≤ v) (top : v ≤ 2/9-9/50) :
    6*z-3*r^2+3*v^2 ≤ 667/675 := by
  nlinarith [short r z h hz, pow_le_pow_left₀ hv top 2]

theorem noRecord (r z v e : ℕ → ℝ) (R Z V : ℝ)
    (hr : Tendsto r atTop (𝓝 R)) (hz : Tendsto z atTop (𝓝 Z))
    (hv : Tendsto v atTop (𝓝 V)) (he : Tendsto e atTop (𝓝 0))
    (h : R ≤ 9/50) (k : Z ≤ R) (l : 0 ≤ V) (m : V ≤ 2/9-9/50) :
    ¬ (∀ᶠ i in atTop, 1 ≤ 6*z i-3*(r i)^2+3*(v i)^2+e i) := by
  intro ledger
  have a := ge_of_tendsto ((((hz.const_mul 6).sub ((hr.pow 2).const_mul 3)).add
    ((hv.pow 2).const_mul 3)).add he) ledger
  linarith [thin R Z V h k l m]

theorem shortRow (t p H : ℝ) (ht : 0 < t) (hp : t^9 < p)
    (h : H ≤ t^10) : H/p < t := by
  have hp0 : 0 < p := lt_trans (by positivity) hp
  rw [div_lt_iff₀ hp0]
  exact lt_of_le_of_lt h (by nlinarith [mul_lt_mul_of_pos_left hp ht])

theorem uniqueLabel (p q t x : ℝ) (ht : 0 < t) (big : Real.sqrt 3 ≤ t^3)
    (hp : t^9 < p) (hq : t^9 < q)
    (hx : x ≤ Real.sqrt 3*t^15) : x < p*q := by
  have a := mul_le_mul_of_nonneg_right big (show 0 ≤ t^15 by positivity)
  have b := mul_lt_mul_of_pos_left hp (show 0 < t^9 by positivity)
  have c := mul_lt_mul_of_pos_left hq (show 0 < p from lt_trans (by positivity) hp)
  nlinarith

theorem evenPart (T P D odd : ℝ) (h : odd=T^4-3*P^2+2*D)
    (hd : 0 ≤ D) (hdp : D ≤ P^2) : odd ≤ T^4 ∧ T^4 ≤ odd+3*P^2 := by
  constructor <;> nlinarith

theorem evenLimit (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 2/9) :
    3*r^2 ≤ 4/27 := by
  nlinarith [pow_le_pow_left₀ lo hi 2]
end PrimeDilate
#print axioms PrimeDilate.mask
#print axioms PrimeDilate.width
#print axioms PrimeDilate.telescope
#print axioms PrimeDilate.expand
#print axioms PrimeDilate.large
#print axioms PrimeDilate.short
#print axioms PrimeDilate.barrier
#print axioms PrimeDilate.margin
#print axioms PrimeDilate.shortWidth
#print axioms PrimeDilate.beta
#print axioms PrimeDilate.logGain
#print axioms PrimeDilate.obstruction
#print axioms PrimeDilate.exclude
#print axioms PrimeDilate.slice
#print axioms PrimeDilate.thin
#print axioms PrimeDilate.noRecord
#print axioms PrimeDilate.shortRow
#print axioms PrimeDilate.uniqueLabel
#print axioms PrimeDilate.evenPart
#print axioms PrimeDilate.evenLimit
