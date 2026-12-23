import Std
namespace Fiber900
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {A B C : Type}
def Recovers (r : A → B) (f : A → C) := ∃ d : B → C, ∀ a, d (r a) = f a

theorem criterion [Nonempty C] (r : A → B) (f : A → C) :
    Recovers r f ↔ ∀ a b, r a = r b → f a = f b := by
  classical
  constructor
  · rintro ⟨d,hd⟩ a b h
    rw [← hd a, ← hd b, h]
  · intro h
    refine ⟨fun y => if p : ∃ a, r a = y then f p.choose else Classical.choice (inferInstance : Nonempty C), ?_⟩
    intro a
    have p : ∃ x, r x = r a := ⟨a,rfl⟩
    simp only [dite_eq_left p]
    exact h _ _ p.choose_spec

-- RouteWitness.clock and Cube.routes with their original prime alphabet.
def clock : Nat → List Nat → Nat
  | _, [] => 0
  | x, p::ps => x + clock (x*p) ps
def routes : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, n => [2,3,5,7,11,13].flatMap fun p =>
    if n%p = 0 then (routes k (n/p)).map (p :: ·) else []
def table := (routes 6 900).map fun ps => (clock 1 ps, ps)
def times := table.map Prod.fst
def lows : List Nat := [244,283,289,291,319,321]
theorem sample : clock 1 [3,2,3,2,5,5] = 244 ∧ clock 1 [3,5,5,2,3,2] = 694 := by decide
theorem census : times.length = 90 ∧ times.Nodup ∧ (times.filter fun t => times.contains (t+450)).length = 6 ∧ (lows.all fun t => times.contains t && times.contains (t+450)) = true := by decide +kernel
def grid : List Int := [-2,-1,1,2]
structure H where
  t : Nat
  a : Int
  b : Int
  ok : t ∈ lows ∧ a ∈ grid ∧ b ∈ grid
-- Coefficient in the earlier phase frame in RouteWeights.signed_remainder.
def target (x : H) := x.a - x.b
def zero (x : H) := decide (target x = 0)
def rel (x : H) := decide (x.a*x.b > 0)
-- Energy per frequency in each conductor. Arithmetic formula only.
def energy (x : H) (q : Nat) := (x.a + (-1 : Int)^(900/q)*x.b)^2
def plus : H := ⟨244,1,-1,by decide⟩
def minus : H := ⟨244,-1,1,by decide⟩
def tie : H := ⟨244,1,1,by decide⟩
def unequal : H := ⟨244,1,2,by decide⟩

theorem flip : energy plus = energy minus := by
  funext q
  change (1 + (-1 : Int)^(900/q)*(-1))^2 = (-1 + (-1 : Int)^(900/q)*1)^2
  generalize 900 / q = n
  have p : (-1 : Int)^n = 1 ∨ (-1 : Int)^n = -1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Int.pow_succ]; rcases ih with h|h <;> simp [h]
  rcases p with h|h <;> rw [h] <;> decide

theorem hidden_orientation : ¬ Recovers (fun x : H => (x.t,rel x, energy x)) target := by
  intro h
  exact (by decide : target plus ≠ target minus)
    ((criterion _ _).mp h plus minus (by simp only [flip]; rfl))

theorem hidden_magnitude : ¬ Recovers (fun x : H => (x.t,rel x)) zero := by
  intro h
  exact (by decide : zero tie ≠ zero unequal) ((criterion _ _).mp h tie unequal rfl)

theorem energy_decides_zero : Recovers (fun x => energy x 900) zero := by
  refine ⟨fun v => decide (v = 0), ?_⟩
  rintro ⟨t,a,b,_,ha,hb⟩
  simp [grid] at ha hb
  rcases ha with h|h|h|h <;> rcases hb with i|i|i|i <;> subst a <;> subst b <;> rfl

theorem signed_weights : Recovers (fun x : H => (x.a,x.b)) target :=
  ⟨fun p => p.1 - p.2, fun _ => rfl⟩

#print axioms criterion
#print axioms sample
#print axioms census
#print axioms flip
#print axioms hidden_orientation
#print axioms hidden_magnitude
#print axioms energy_decides_zero
#print axioms signed_weights
end Fiber900
