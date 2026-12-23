import Init
namespace PhaseCross
-- a,c are absolute half sums ordered by magnitude. i*c ≤ m*a ≤ (i+1)*c.
-- U is signed within-half excess. X and Y are sums of a² and c².
def lo (m i X Y : Int) := 4 * (m*m*X + i*(i+1)*Y)
def hi (m i X Y : Int) := 4*m*m*X + (2*i+1)^2*Y
def scale (m i : Int) := 2*m*(2*i+1)
theorem layer (m i a c : Int) (hl : i*c ≤ m*a) (hr : m*a ≤ (i+1)*c) :
    lo m i (a*a) (c*c) ≤ scale m i * (2*a*c) ∧
    scale m i * (2*a*c) ≤ hi m i (a*a) (c*c) := by
  have h := Int.mul_nonneg (Int.sub_nonneg.mpr hl) (Int.sub_nonneg.mpr hr)
  have g := Int.sq_nonneg (2*m*a-(2*i+1)*c)
  unfold lo scale hi
  constructor <;> grind
theorem width (m i X Y : Int) : hi m i X Y - lo m i X Y = Y := by
  unfold hi lo
  grind
def total (f : Int × Int → Int) (rs : List (Int × Int)) := (rs.map f).sum
def X := total fun r => r.1*r.1
def Y := total fun r => r.2*r.2
def cross := total fun r => 2*r.1*r.2
theorem bin (m i : Int) (rs : List (Int × Int))
    (valid : ∀ r ∈ rs, i*r.2 ≤ m*r.1 ∧ m*r.1 ≤ (i+1)*r.2) :
    lo m i (X rs) (Y rs) ≤ scale m i * cross rs ∧
    scale m i * cross rs ≤ hi m i (X rs) (Y rs) := by
  induction rs with
  | nil => simp [X,Y,cross,total,lo,hi]
  | cons r rs ih =>
    have hh := valid r (by simp)
    have hr := layer m i r.1 r.2 hh.1 hh.2
    have ht := ih (fun s hs => valid s (by simp [hs]))
    simp only [X,Y,cross,total,List.map_cons,List.sum_cons,lo,hi,scale] at *
    constructor <;> grind
end PhaseCross

namespace PhaseCross
theorem tangent (rs : List (Int × Int)) (p q : Int) :
    p*q*cross rs ≤ p*p*X rs + q*q*Y rs := by
  induction rs with
  | nil => simp [X,Y,cross,total]
  | cons r rs ih =>
    have h := Int.sq_nonneg (p*r.1-q*r.2)
    simp only [X,Y,cross,total,List.map_cons,List.sum_cons] at ih ⊢
    grind
theorem cauchy (rs : List (Int × Int)) (hx : 0 < X rs) :
    cross rs * cross rs ≤ 4*X rs*Y rs := by
  have h := tangent rs (cross rs) (2*X rs)
  have step : X rs * (cross rs * cross rs) ≤ X rs * (4*X rs*Y rs) := by grind
  exact Int.le_of_mul_le_mul_left step hx
theorem signedSplit (l r q : Int) :
    (l+r)^2-q = l*l+r*r-q+2*l*r := by grind
def binZero (l r : Int) := l < 0 ∧ r < 0 ∧ 4*(-l) < -r
theorem lostPairing :
    binZero (-6) (-30) ∧ binZero (-2) (-35) ∧
    binZero (-2) (-30) ∧ binZero (-6) (-35) ∧
    ((-6:Int)^2 + (-2)^2 = (-2)^2 + (-6)^2) ∧
    (-2:Int) + 2*((-2)*(-30)+(-6)*(-35)-((-6)*(-30)+(-2)*(-35))) = 38 := by unfold binZero; decide
theorem swap (a b c d : Int) :
    (c+b)^2+(a+d)^2-((a+b)^2+(c+d)^2) = 2*(a-c)*(d-b) := by grind
end PhaseCross
#print axioms PhaseCross.bin
#print axioms PhaseCross.width
#print axioms PhaseCross.cauchy
#print axioms PhaseCross.signedSplit
#print axioms PhaseCross.swap
#print axioms PhaseCross.lostPairing

