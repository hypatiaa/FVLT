import MatchingArc

namespace LocalRound

theorem jump (a b c d : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (hc : |c| ≤ 2) (hd : |d| ≤ 2) : |(a-b)+(c-d)| ≤ 8 := by
  exact MatchingArc.repaired a b c d ha hb hc hd

theorem near (a b t : ℝ) (h : a ≤ t) (k : t ≤ b) (j : b-a ≤ 8) :
    |a-t| ≤ 4 ∨ |b-t| ≤ 4 := by
  rw [abs_le, abs_le]
  by_cases z : t-a ≤ 4
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem convex (x y u B : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hx : |x| ≤ B) (hy : |y| ≤ B) : |(1-u)*x+u*y| ≤ B := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr hv)]
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left hy hu]

theorem steer (a b x y u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    let t := u*(b-a)-((1-u)*x+u*y)
    min 0 (b-a)-4 ≤ t ∧ t ≤ max 0 (b-a)+4 := by
  have h := abs_le.mp (convex x y u 4 hu hv hx hy)
  dsimp
  rcases le_total 0 (b-a) with k|k
  · rw [min_eq_left k, max_eq_right k]
    constructor <;> nlinarith
  · rw [min_eq_right k, max_eq_left k]
    constructor <;> nlinarith

theorem carry (a b x y u s r m p B ε : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hx : |a-m-x| ≤ B) (hy : |b-p-y| ≤ B)
    (hr : |s-a-(u*(b-a)-((1-u)*x+u*y))-r| ≤ ε) :
    |s-((1-u)*m+u*p)-r| ≤ B+ε := by
  have h := convex _ _ u B hu hv hx hy
  rw [abs_le] at *
  constructor <;> linarith

theorem finish (s m r : ℝ) (hr : |r| ≤ 4) (h : |s-m-r| ≤ 1) :
    |s-m| ≤ 5 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem transfer (W D q m s C : ℝ) (hD : 1 ≤ D) (h : W = q+2*(D-1)*m)
    (hq : |q| ≤ 2*D) (hs : |s| ≤ C) (he : |s-m| ≤ 5) :
    |W| ≤ (2*C+12)*D := by
  have hm : |m| ≤ C+5 := by
    rw [abs_le] at *
    constructor <;> linarith
  have hp : 0 ≤ 2*(D-1) := by linarith
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hp]
  nlinarith [mul_le_mul_of_nonneg_left hm hp, abs_nonneg s]

end LocalRound
#print axioms LocalRound.jump
#print axioms LocalRound.near
#print axioms LocalRound.convex
#print axioms LocalRound.steer
#print axioms LocalRound.carry
#print axioms LocalRound.finish
#print axioms LocalRound.transfer
