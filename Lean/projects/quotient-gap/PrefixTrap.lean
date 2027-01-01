import EdgeShift
namespace PrefixTrap

theorem choose (x : ℝ) :
    |x + (if x ≤ 0 then (1:ℝ) else -1)| ≤ max 1 (|x|-1) := by
  split
  · rw [abs_of_nonpos (by assumption : x ≤ 0)]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (1:ℝ) (-x-1), le_max_right (1:ℝ) (-x-1)]
  · rw [abs_of_pos (by linarith : 0 < x)]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (1:ℝ) (x-1), le_max_right (1:ℝ) (x-1)]

theorem forced (x y : ℝ) (h : |y| ≤ 1) : |x+y| ≤ |x|+1 :=
  (abs_add_le x y).trans (by linarith)

theorem stepBound (d d' a b K : ℝ) (h : d' ≤ max 1 (d+a))
    (hd : d ≤ K+b) (hk : 1 ≤ K) :
    d' ≤ K+max 0 (b+a) := by
  apply h.trans
  exact max_le (by linarith [le_max_left (0:ℝ) (b+a)])
    (by linarith [le_max_right (0:ℝ) (b+a)])

theorem splitBill (m p c : ℝ) (hc : c^2=2) :
    2*m^2-p^2 = (c*m-p)*(c*m+p) := by
  linear_combination -m^2 * hc

theorem bill (m p c D T : ℝ) (hc : c^2=2)
    (hd : |c*m-p| ≤ D) (ht : |c*m+p| ≤ T) :
    |2*m^2-p^2| ≤ D*T := by
  rw [splitBill m p c hc, abs_mul]
  exact mul_le_mul hd ht (abs_nonneg _) ((abs_nonneg _).trans hd)

theorem nullFactor (r q c : ℂ) (hc : c^2=2)
    (h : (c-1)*r+q=c) : 2*(r-1)^2-(r-q)^2=0 := by
  have he : r-q=c*(r-1) := by linear_combination -h
  rw [he,mul_pow,hc]
  ring

theorem survives (u v : ℂ) (hu : 1 < ‖u‖) (hv : 2 < ‖v‖) :
    (u-1)*(v+1) ≠ 0 := by
  apply mul_ne_zero
  · intro h
    rw [sub_eq_zero.mp h,norm_one] at hu
    linarith
  · intro h
    have e : v = -1 := by linear_combination h
    rw [e,norm_neg,norm_one] at hv
    linarith

theorem retain (a b z : ℂ) (h : z ≠ 0) (ha : a=0) (hb : b ≠ 0) :
    a/z^2+b/z^2 ≠ 0 := by
  rw [ha,zero_div,zero_add]
  exact div_ne_zero hb (pow_ne_zero _ h)
end PrefixTrap
#print axioms PrefixTrap.choose
#print axioms PrefixTrap.forced
#print axioms PrefixTrap.stepBound
#print axioms PrefixTrap.splitBill
#print axioms PrefixTrap.bill
#print axioms PrefixTrap.nullFactor
#print axioms PrefixTrap.survives
#print axioms PrefixTrap.retain
