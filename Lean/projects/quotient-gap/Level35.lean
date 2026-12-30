import Mathlib

namespace Level35

theorem candidates : ∀ a : Fin 37, 20 < a.val → a.val%2 ≠ 0 → a.val%3 ≠ 0 →
    a.val ≠ 25 → a.val = 23 ∨ a.val = 29 ∨ a.val = 31 ∨ a.val = 35 := by decide

theorem window (n g : ℕ) (hl : 1225*g^2 ≤ 3*n^2) (hu : 3*n^2 < 1369*g^2) :
    20*g < n ∧ n < 23*g := by
  constructor
  · by_contra! h
    nlinarith [Nat.mul_le_mul h h]
  · by_contra! h
    nlinarith [Nat.mul_le_mul h h]

def seat (a : ℕ) : Prop := a = 23 ∨ a = 29 ∨ a = 31 ∨ a = 35

theorem spacing (a b : ℕ) (ha : seat a) (hb : seat b) (h : a < b) :
    37*a < 35*b := by unfold seat at *; omega

theorem disjoint (a b g h H : ℕ) (ha : seat a) (hb : seat b)
    (hg : 35*g ≤ H) (hh : H < 37*h) (hab : a < b) :
    a*g < b*h := by
  have t := spacing a b ha hb hab
  have hp : 0 < h := by omega
  nlinarith [Nat.mul_le_mul_left a (show 35*g ≤ 37*h by omega),Nat.mul_lt_mul_of_pos_right t hp]

def k (x y p : ℕ) : ℤ := 1 + if 3*x < 2*p*y ∧ 2*p*y ≤ 4*x then 1 else 0

theorem weights (x y : ℕ) (hl : 1225*y ≤ 3*x) (hu : 3*x < 1369*y) :
    k x y 667 = 1 + (if 3*x < 1334*y then 1 else 0) ∧
    k x y 713 = 2 ∧ k x y 805 = 2 ∧
    k x y 899 = 1 + (if 899*y ≤ 2*x then 1 else 0) ∧
    k x y 1015 = 1 ∧ k x y 1085 = 1 := by
  unfold k
  norm_num
  split_ifs <;> omega

theorem exclusive (x y : ℕ) : ¬ (3*x < 1334*y ∧ 899*y ≤ 2*x) := by omega

def block (a b c d l u : ℤ) : ℤ :=
  (1+l)*a*b + 2*a*c + (1+u)*b*c - d*(2*a+b+c)

theorem complete (l u : ℤ) : block 1 1 1 1 l u = l+u := by unfold block; ring

theorem lost35 (l u : ℤ) : block 1 1 1 0 l u = 4+l+u := by unfold block; ring

theorem lost31 (l u : ℤ) : block 1 1 0 1 l u = l-2 := by unfold block; ring

theorem bounds : ∀ a b c d l u : Fin 2, l.val + u.val ≤ 1 →
    -2 ≤ block a.val b.val c.val d.val l.val u.val ∧
    block a.val b.val c.val d.val l.val u.val ≤ 5 := by decide

theorem positiveMean (a b c d : ℚ) (ha : a = 23/24) (hb : b = 29/30)
    (hc : c = 31/32) (hd : d = 35/48) :
    4/5 < a*b + 2*a*c + b*c - d*(2*a+b+c) := by
  rw [ha,hb,hc,hd]
  norm_num

theorem truncation (x y z M n : ℤ) (ht : |z| ≤ 10*n) (h : |x+y| ≤ M*n) :
    |x+y+z| ≤ (M+10)*n := by
  rw [abs_le] at *
  constructor <;> nlinarith

theorem perfect (l u : ℤ) (hl : l = 0 ∨ l = 1) (hu : u = 0 ∨ u = 1)
    (hx : l+u ≤ 1) :
    ((1+l = 1) ∨ (2:ℤ) = 1 ∨ 1+u = 2) ↔ l = 0 := by omega

theorem overlap :
    1108^2 ≤ 3*640^2 ∧ 3*640^2 < 1109^2 ∧
    35*31 ≤ 1108 ∧ 1108 < 37*31 ∧
    37*29 ≤ 1108 ∧ 1108 < 41*29 ∧
    29*31 = 899 ∧ 31*29 = 899 ∧
    640 < 23*29 ∧ 35*31 ≤ 1108 ∧
    Nat.gcd 899 1085 = 31 ∧ Nat.gcd 899 667 = 29 ∧
    block 1 1 0 1 1 0 = -1 := by decide

end Level35

#print axioms Level35.perfect
#print axioms Level35.overlap
#print axioms Level35.candidates
#print axioms Level35.window
#print axioms Level35.spacing
#print axioms Level35.disjoint
#print axioms Level35.weights
#print axioms Level35.exclusive
#print axioms Level35.complete
#print axioms Level35.lost35
#print axioms Level35.lost31
#print axioms Level35.bounds
#print axioms Level35.positiveMean
#print axioms Level35.truncation
