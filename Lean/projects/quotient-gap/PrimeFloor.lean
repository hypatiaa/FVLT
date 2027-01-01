import Mathlib
namespace PrimeFloor
def quad (s n : ℝ) := s^4 - (6*n-8)*s^2 + 3*n*(n-2)
def third (s n : ℝ) := s^3 - (3*n-2)*s
def marked (p c n : ℝ) :=
  p*(p-1)*(6*(c^2-n)-4*(p-2)*c+(p-2)*(p-3))

theorem addSite (s n a : ℝ) (ha : a^2 = 1) :
    quad (s+a) (n+1) = quad s n + 4*a*third s n := by
  unfold quad third
  linear_combination (6*s^2+4*a*s+a^2-6*n+3)*ha

theorem addThird (s n a : ℝ) (ha : a^2 = 1) :
    third (s+a) (n+1) = third s n + 3*a*(s^2-n) := by
  unfold third
  linear_combination (3*s+a)*ha

theorem addPair (s n a : ℝ) (ha : a^2 = 1) :
    (s+a)^2-(n+1) = s^2-n+2*a*s := by nlinarith

theorem split (p c n : ℝ) :
    quad (c-p) (n+p) = quad c n - 4*p*third c n + marked p c n := by
  unfold quad third marked
  ring

theorem complete (p c n : ℝ) :
    3*marked p c n = p*(p-1)*(2*(3*c-(p-2))^2+(p-2)*(p-5)-18*n) := by
  unfold marked
  ring

theorem lower (p c n : ℝ) (hp : 0 ≤ p*(p-1)) :
    p*(p-1)*((p-2)*(p-5)-18*n) ≤ 3*marked p c n := by
  rw [complete]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (3*c-(p-2))]) hp

theorem uniform (p c n H : ℝ) (hp : 0 ≤ p*(p-1)) (po : 0 ≤ p)
    (hn : 0 ≤ n) (h : p+n ≤ H) :
    p^4 ≤ 3*marked p c n + 18*H*p^2 := by
  have u := lower p c n hp
  nlinarith [mul_nonneg po hn, mul_nonneg hp (show (0:ℝ) ≤ 10 by norm_num),
    mul_le_mul_of_nonneg_right h (sq_nonneg p), mul_nonneg po (sq_nonneg p)]

theorem reserve (p H : ℝ) : 18*H*p^2 ≤ p^4/2+162*H^2 := by
  nlinarith [sq_nonneg (p^2-18*H)]

theorem floorBound (p c n H : ℝ) (hp : 0 ≤ p*(p-1)) (po : 0 ≤ p)
    (hn : 0 ≤ n) (h : p+n ≤ H) :
    p^4 ≤ 6*marked p c n + 324*H^2 := by
  linarith [uniform p c n H hp po hn h, reserve p H]

theorem tangent (p m : ℝ) :
    4*m^3*p - 3*m^4 ≤ p^4 := by
  nlinarith [mul_nonneg (sq_nonneg (p-m))
    (show 0 ≤ (p+m)^2+2*m^2 by positivity)]

theorem balance (p c n H : ℝ) (hp : 0 ≤ p*(p-1)) (po : 0 ≤ p)
    (hn : 0 ≤ n) (h : p+n ≤ H) :
    p^4 + 6*(quad c n - 4*p*third c n) ≤ 6*quad (c-p) (n+p) + 324*H^2 := by
  rw [split]
  linarith [floorBound p c n H hp po hn h]

theorem sharp (p c n : ℝ) :
    3*marked p c n - p*(p-1)*((p-2)*(p-5)-18*n) =
    2*p*(p-1)*(3*c-(p-2))^2 := by
  rw [complete]
  ring
theorem zeroExact (c n : ℝ) :
    quad c n + 6*n^2+6*n = (c^2-3*n)^2+8*c^2 := by
  unfold quad
  ring

theorem fullTransfer (s m H : ℝ) (hm : 0 ≤ m) (mh : m ≤ H) (hi : m ≤ m^2) :
    s^4 ≤ 2*quad s m + 42*H^2 := by
  unfold quad
  have h2 : m^2 ≤ H^2 := by gcongr
  nlinarith [sq_nonneg (s^2-6*m), sq_nonneg s]

theorem needSingle (p c n H : ℝ) (hp : 0 ≤ p*(p-1)) (po : 0 ≤ p)
    (hn : 0 ≤ n) (h : p+n ≤ H) (hi : n ≤ n^2) :
    p^4 + 3*c^4 ≤ 6*quad (c-p) (n+p) + 24*p*third c n + 450*H^2 := by
  linarith [balance p c n H hp po hn h, fullTransfer c n H hn (by linarith) hi]

theorem upperTransfer (s m H : ℝ) (hm : 0 ≤ m) (mh : m ≤ H) (hs : |s| ≤ m) :
    quad s m ≤ s^4 + 11*H^2 := by
  unfold quad
  have h2 : m^2 ≤ H^2 := by gcongr
  have s2 : s^2 ≤ m^2 := by nlinarith [sq_abs s, mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ m + |s| by positivity)]
  nlinarith [mul_nonneg hm (sq_nonneg s)]
end PrimeFloor
#print axioms PrimeFloor.addSite
#print axioms PrimeFloor.addThird
#print axioms PrimeFloor.addPair
#print axioms PrimeFloor.split
#print axioms PrimeFloor.complete
#print axioms PrimeFloor.lower
#print axioms PrimeFloor.uniform
#print axioms PrimeFloor.reserve
#print axioms PrimeFloor.floorBound
#print axioms PrimeFloor.tangent
#print axioms PrimeFloor.balance
#print axioms PrimeFloor.sharp
#print axioms PrimeFloor.zeroExact
#print axioms PrimeFloor.fullTransfer
#print axioms PrimeFloor.needSingle
#print axioms PrimeFloor.upperTransfer
