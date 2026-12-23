import Init
namespace Gap
def address (N a c : Nat) := Nat.gcd N ((64*a-c)/Nat.gcd a c)
-- Both rows are above 1/64 and below 2/64. At m=128 their center is 3/128.
def width (m j a c : Nat) : Nat :=
 let e : Int := (m:Int)*a-(j:Int)*c
 let z : Int := 2*(j:Int)*c*c+((8*(c/4)+3:Nat):Int)*e
 let E : Int := 3*(e.natAbs:Int)
 let den : Int := 2*(m:Int)
 (2*((z+E)/den+((-z+E)/den))).toNat
def saves (a c : Nat) := width 128 3 a c < width 64 1 a c
theorem twins :
 319 < 64*5 ∧ 64*9 < 2*319 ∧ Nat.gcd 5 319=1 ∧ Nat.gcd 9 319=1 ∧
 address 720720 5 319=1 ∧ address 720720 9 319=1 ∧
 width 64 1 5 319=0 ∧ width 128 3 5 319=14 ∧
 width 64 1 9 319=24 ∧ width 128 3 9 319=8 := by decide
theorem noRule (f : Nat → Nat → Prop) :
 ¬ ∀ a c : Nat, c < 64*a → 64*a < 2*c →
 (f c (address 720720 a c) ↔ saves a c) := by
 intro h
 have x := h 5 319 (by decide) (by decide)
 have y := h 9 319 (by decide) (by decide)
 rw [show address 720720 5 319 = 1 by decide] at x
 rw [show address 720720 9 319 = 1 by decide] at y
 exact (show ¬ saves 5 319 by unfold saves; decide) (x.mp (y.mpr (by unfold saves; decide)))
#print axioms twins
#print axioms noRule
end Gap
