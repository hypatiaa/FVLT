import GlobalSlope

namespace SharedPrice

theorem mean (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  have h : 0 ≤ (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2)/2 +
      3*(x*(y-z)^2+y*(z-x)^2+z*(x-y)^2) := by positivity
  linarith only [h]

theorem heron (a b c u v r s : ℝ) (ha : a^2 = u^2+v^2)
    (hb : b^2 = r^2+s^2) (hc : c^2 = (u+r)^2+(v+s)^2) :
    4*(v*r-u*s)^2 = (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) := by
  calc
    _ = 4*a^2*b^2 - (c^2-a^2-b^2)^2 := by rw [ha,hb,hc]; ring
    _ = _ := by ring

theorem price (x y z D : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hd : D^2 = 4*(x+y+z)*x*y*z) :
    27*D^2 ≤ 4*(x+y+z)^4 := by
  rw [hd]
  have h := mul_le_mul_of_nonneg_left (mean x y z hx hy hz) (show 0 ≤ 4*(x+y+z) by positivity)
  linarith only [h]

theorem orientation (x y u v : ℤ) :
    (y*u-x*v) + (v*x-u*y) = 0 := by ring

theorem combine (l r x y u v : ℤ) :
    2*(l+r+y*u) - (x+u)*(y+v) =
    (2*l-x*y)+(2*r-u*v)+(y*u-x*v) := by
  exact GlobalSlope.merge l r x y u v

theorem band (a b : ℝ) (ha : 120/100 ≤ a) (ha' : a ≤ 121/100)
    (hb : 120/100 ≤ b) (hb' : b ≤ 121/100) :
    a*b < 3/2 ∧ 3/2 < a*(101/95*b) ∧ 3/2 < (101/95*a)*(101/95*b) ∧
    (101/95*a)*(101/95*b) < 2 ∧ a*(101/95*b) < 2 := by
  have lo := mul_le_mul ha hb (by norm_num) (by linarith)
  have hi := mul_le_mul ha' hb' (by linarith) (by norm_num)
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem control (a b : ℝ) (ha : 241/200 ≤ a) (ha' : a ≤ 121/100)
    (hb : 241/200 ≤ b) (hb' : b ≤ 121/100) :
    1 < 79/95*a ∧ (85/95*a)*(101/95*b) < 3/2 ∧
    85/95*a-79/95*a = 101/95*a-a := by
  have hi := mul_le_mul ha' hb' (by linarith) (by norm_num)
  refine ⟨by linarith, by linarith, by ring⟩

theorem charge (p q : ℤ) :
    p*q+2*p*(-q)+2*(-p)*q+2*(-p)*(-q) = -p*q := by ring

theorem four (w a b p q : ℤ) :
    w - (w-2*a-p^2) - (w-2*b-q^2) + (w-2*(a+b)-(p+q)^2) = -2*p*q := by ring

theorem swapFour (w a b c d k : ℤ) :
    (w-2*(c+d)) - (w-2*(a+d)-k^2) - (w-2*(c+b)-k^2) +
    (w-2*(a+b)-(k+k)^2) = -2*k^2 := by ring

theorem floorBound (w x y z k B : ℤ) (h : w-x-y+z = -2*k^2)
    (hw : |w| ≤ B) (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |z| ≤ B) :
    k^2 ≤ 2*B := by
  rw [abs_le] at hw hx hy hz
  linarith

end SharedPrice
#print axioms SharedPrice.mean
#print axioms SharedPrice.heron
#print axioms SharedPrice.price
#print axioms SharedPrice.orientation
#print axioms SharedPrice.combine
#print axioms SharedPrice.band
#print axioms SharedPrice.control
#print axioms SharedPrice.swapFour
#print axioms SharedPrice.charge
#print axioms SharedPrice.four
#print axioms SharedPrice.floorBound
