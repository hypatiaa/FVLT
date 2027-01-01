import OneProduct
namespace Tooth
def Q (a b c x : ℝ) := a*x^2 + b*x + c

theorem annihilate (a b c x d : ℝ) :
    Q a b c x - 3*Q a b c (x+d) + 3*Q a b c (x+2*d)
      - Q a b c (x+3*d) = 0 := by
  unfold Q
  ring

def tooth (t d : ℝ) :=
  (max t 0)^2 - 3*(max (t-d) 0)^2 + 3*(max (t-2*d) 0)^2 -
    (max (t-3*d) 0)^2

theorem left (t d : ℝ) (hd : 0 < d) (h : t ≤ 0) : tooth t d = 0 := by
  unfold tooth
  rw [max_eq_right h, max_eq_right (by linarith : t-d ≤ 0),
    max_eq_right (by linarith : t-2*d ≤ 0), max_eq_right (by linarith : t-3*d ≤ 0)]
  ring

theorem right (t d : ℝ) (hd : 0 < d) (h : 3*d ≤ t) : tooth t d = 0 := by
  unfold tooth
  repeat' rw [max_eq_left (by linarith)]
  ring

theorem inside (t d : ℝ) (hd : 0 < d) (h : 0 < t) (k : t < 3*d) :
    0 < tooth t d := by
  unfold tooth
  rw [max_eq_left h.le, max_eq_right (by linarith : t-3*d ≤ 0)]
  by_cases a : t ≤ d
  · rw [max_eq_right (by linarith : t-d ≤ 0), max_eq_right (by linarith : t-2*d ≤ 0)]
    nlinarith
  rw [max_eq_left (by linarith : 0 ≤ t-d)]
  by_cases b : t ≤ 2*d
  · rw [max_eq_right (by linarith : t-2*d ≤ 0)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ t-d) (by linarith : 0 ≤ 2*d-t)]
  rw [max_eq_left (by linarith : 0 ≤ t-2*d)]
  nlinarith [sq_pos_of_pos (by linarith : 0 < 3*d-t)]

theorem balance (a b : ℝ) : b*a-a*b=0 := by ring

theorem negative (a b : ℝ) :
    b^2*a^2 - 2*a*b*(2*a*b) + a^2*b^2 = -2*a^2*b^2 := by ring

theorem margin (x e : ℝ) (h : |x + 2*e| ≤ e) : x ≤ -e := by
  have := (abs_le.mp h).2
  linarith
end Tooth
#print axioms Tooth.annihilate
#print axioms Tooth.left
#print axioms Tooth.right
#print axioms Tooth.inside
#print axioms Tooth.balance
#print axioms Tooth.negative
#print axioms Tooth.margin
namespace Tooth
theorem shares (x : ℝ) (h : |x| ≤ 2) :
    0 ≤ 1/2 + x/4 ∧ 0 ≤ 1/2 - x/4 ∧ (1/2+x/4)+(1/2-x/4)=1 := by
  have := abs_le.mp h
  constructor
  · linarith
  constructor <;> linarith

theorem budget (x y : ℝ) :
    (1/2+x/4)*(1/2+y/4) + (1/2+x/4)*(1/2-y/4) +
    (1/2-x/4)*(1/2+y/4) + (1/2-x/4)*(1/2-y/4) = 1 := by ring

theorem recombine (w m q : ℝ) :
    (w/4+m/4+q/16)+2*(w/4-q/16)+(w/4-m/4+q/16)=w := by ring
end Tooth
#print axioms Tooth.shares
#print axioms Tooth.budget
#print axioms Tooth.recombine
namespace Tooth
theorem whole (s x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    ⌊s+x⌋ - ⌊s⌋ = 0 ∨ ⌊s+x⌋ - ⌊s⌋ = 1 := by
  have ha : ⌊s⌋ ≤ ⌊s+x⌋ := Int.floor_mono (by linarith)
  have hb : ⌊s+x⌋ ≤ ⌊s+1⌋ := Int.floor_mono (by linarith)
  rw [Int.floor_add_one] at hb
  omega

theorem signedPrefix (s t : ℝ) :
    |((⌊s⌋ : ℝ) - (⌊t⌋ : ℝ)) - (s-t)| < 1 := by
  have a := Int.floor_le s
  have b := Int.lt_floor_add_one s
  have c := Int.floor_le t
  have d := Int.lt_floor_add_one t
  rw [abs_lt]
  constructor <;> linarith
end Tooth
#print axioms Tooth.whole
#print axioms Tooth.signedPrefix
