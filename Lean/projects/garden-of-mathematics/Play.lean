import Garden
namespace GardenPlay
open Garden
set_option maxHeartbeats 4000000

def divisors (n : Nat) := (List.range (n+1)).filter (fun d => d != 0 && n % d == 0)
def box (p q r a b c : Nat) := (List.range a).flatMap fun i =>
  (List.range b).flatMap fun j => (List.range c).map fun k => p^i*q^j*r^k

def fits (n p q r a b c : Nat) :=
  let xs := box p q r a b c
  let ds := divisors n
  xs.length == ds.length && ds.all (fun d => xs.contains d) && xs.all (fun d => ds.contains d)

theorem boxes : fits 720 2 3 5 5 3 2 ∧ fits 900 2 3 5 3 3 3 ∧
    fits 30 2 3 5 2 2 2 ∧ fits 1001 7 11 13 2 2 2 := by decide +kernel
theorem counts : (divisors 900).length = 27 ∧ (divisors 720).length = 30 ∧
    (divisors 30).length = 8 ∧ (divisors 1001).length = 8 := by decide +kernel
theorem first : 1*2*3 = 6 ∧ 1*3*2 = 6 ∧ (2:Nat) ≠ 3 := by decide
theorem bridge : number a = 18 ∧ number c = 30 ∧ key a = key c ∧ a ≠ c ∧
    18/3 = 6 ∧ 6*5 = 30 ∧ 18*5 = 90 ∧ 90/3 = 30 ∧ distSq a c = 2 := by decide

abbrev Bead := Nat × Nat
def med (x y : Bead) : Bead := (x.1+y.1,x.2+y.2)
def adjacent (x y : Bead) := y.1*x.2 = x.1*y.2+1
theorem grow {x y : Bead} (h : adjacent x y) :
    adjacent x (med x y) ∧ adjacent (med x y) y := by
  simp only [adjacent,med,Nat.add_mul,Nat.mul_add] at *
  omega
theorem base : adjacent (1,3) (1,2) ∧ med (1,3) (1,2) = (2,5) ∧
    med (1,3) (2,5) = (3,8) ∧ med (2,5) (1,2) = (3,7) := by unfold adjacent; decide

-- The two cuts select opposite outer beads, in either orientation.
def rank (x y : Bool) : Nat := if x=y then 1 else 2
def pair (x y z : Bool) := (rank x y,rank y z)
theorem perpendicular : pair false true true = (2,1) ∧
    pair false false true = (1,2) ∧ (2+1)*(1+2) = 9 ∧ 4*2 = 8 := by decide
theorem parallel : pair false true true = (2,1) ∧ (2+2)*(1+1) = 8 := by decide

-- Exact rational height and radial tests for all six displayed generations.
def check (x z : Bead) : Bool :=
  let y := med x z
  let high := x.2 < z.2
  let h := if high then (y,z) else (x,y)
  let above := fun u : Bead => decide
    (2*u.1*h.1.2*h.2.2 > u.2*(h.1.1*h.2.2+h.2.1*h.1.2))
  let outside := fun u : Bead => decide (2*x.2*z.2 > u.2*(x.2+z.2))
  let a := pair (above x) (above y) (above z)
  let b := pair (outside x) (outside y) (outside z)
  a != b && a.1+b.1 == 3 && a.2+b.2 == 3 &&
    x.2 != 0 && z.2 != 0 && x.1.gcd x.2 == 1 && y.1.gcd y.2 == 1 && z.1.gcd z.2 == 1

def tree : Nat → Bead → Bead → Bool
  | 0, _, _ => true
  | n+1,x,z => check x z && tree n x (med x z) && tree n (med x z) z

theorem all63 : tree 6 (1,3) (1,2) = true := by decide +kernel
#print axioms boxes
#print axioms bridge
#print axioms grow
#print axioms all63
end GardenPlay
