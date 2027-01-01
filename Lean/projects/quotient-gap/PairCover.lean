import Mathlib
namespace PairCover

def blocked (a b c d e f : Bool) : Bool := (a || f) && (b || e) && (c || d)

theorem criterion : ∀ a b c d e f : Bool, blocked a b c d e f =
    ((a && b && c) || (a && d && e) || (b && d && f) || (c && e && f) ||
     (a && b && d) || (a && c && e) || (b && c && f) || (d && e && f)) := by decide

def bit (a : Bool) : ℤ := if a then 1 else 0

def score (a b c d e f : ℤ) : ℤ :=
  a*b*c + a*d*e + b*d*f + c*e*f +
  a*b*d*(1-c-e-f) + a*c*e*(1-b-d-f) + b*c*f*(1-a-d-e) + d*e*f*(1-a-b-c) +
  b*c*d*e*f + a*c*d*e*f + a*b*d*e*f + a*b*c*e*f + a*b*c*d*f + a*b*c*d*e - a*b*c*d*e*f

theorem exactScore : ∀ a b c d e f : Bool,
    score (bit a) (bit b) (bit c) (bit d) (bit e) (bit f) = bit (blocked a b c d e f) := by
  decide

theorem singleUse : ∀ a b c d e f : Bool,
    bit (!(a || f)) + bit ((a || f) && !(b || e)) +
    bit ((a || f) && (b || e) && !(c || d)) + bit (blocked a b c d e f) = 1 := by decide

theorem unique (H p q t : ℕ) (a : H < p*p) (b : H < q*q)
    (c : p.Coprime q) (u : p ∣ t) (v : q ∣ t) (w : t ≤ H) : t = 0 := by
  by_contra h
  have k := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (c.mul_dvd_of_dvd_of_dvd u v)
  rcases le_total p q with l|l <;> nlinarith

theorem three (s n : ℤ) :
    s*(s^2-n)-2*(n-1)*s = s^3-(3*n-2)*s := by ring

theorem four (s n : ℤ) :
    s*(s^3-(3*n-2)*s)-3*(n-2)*(s^2-n) =
    s^4-(6*n-8)*s^2+3*n*(n-2) := by ring

theorem charge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*a*b ≤ a^2+b^2 ∧ a*b*(a+b) ≤ a^3+b^3 := by
  constructor
  · nlinarith [sq_nonneg (a-b)]
  · nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]

theorem exponents (t : ℝ) (a : 1/2 ≤ t) (b : t ≤ 1) :
    2-t/2 ≤ 5/2-t ∧ 5/2-3*t/2 ≤ 5/2-t ∧ 3-2*t ≤ 5/2-t ∧ 2-t ≤ 5/2-t := by
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end PairCover

#print axioms PairCover.criterion
#print axioms PairCover.exactScore
#print axioms PairCover.singleUse
#print axioms PairCover.unique
#print axioms PairCover.three
#print axioms PairCover.four
#print axioms PairCover.charge
#print axioms PairCover.exponents
