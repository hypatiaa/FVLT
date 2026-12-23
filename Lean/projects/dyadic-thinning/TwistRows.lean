import CrtRows
namespace Garcia.Crt
def chi (e : Nat) : Int := if e%6 = 1 then 1 else if e%6 = 5 then -1 else 0
theorem chiMul : ∀ a b : Fin 6, chi (a.val*b.val) = chi a.val * chi b.val := by
  decide +kernel
theorem twistEntry (e : Nat) (he : mu e ≠ 0) (w : Int) :
    chi e*w = if e%6=1 then w else -w := by
  rcases support e he with h|h <;> simp [chi,h]

theorem negativeIff (x : Nat) :
    A x < 0 ∧ Bmix x < 0 ↔ net x < - (T x).natAbs := by
  have := accumulated x
  omega

-- Total orbit weights are fixed under arbitrary relabelling of the two classes.
theorem leak (p m u v : Vec) (h : add p m = add u v) :
    mixed p m = mixed u v + (cross u + cross v) - (cross p + cross m) := by
  have g := congrArg cross h
  rw [(splitCross p m).1,(splitCross u v).1] at g
  omega

def weight (j : Nat) := K (j%72)
def mag (j : Nat) := ((weight j).natAbs : Int)
def flip (i j : Nat) := if (weight i < 0 ↔ weight j < 0) then (0:Int) else 1
theorem signed72 (i j : Nat) :
    weight i * weight j = (1 - 2*flip i j) * (mag i * mag j) := by
  unfold mag flip
  by_cases a : weight i < 0 <;> by_cases b : weight j < 0 <;>
    split <;> try contradiction
  all_goals
    have u : ((weight i).natAbs : Int) = if weight i < 0 then -weight i else weight i := by split <;> omega
    have v : ((weight j).natAbs : Int) = if weight j < 0 then -weight j else weight j := by split <;> omega
    rw [u,v]
    simp [a,b] <;> grind

theorem pairDifference (i j : Nat) (w : Int) :
    2*w*(weight i*weight j) - 2*w*(mag i*mag j) =
      -4*w*flip i j*(mag i*mag j) := by
  rw [signed72]
  grind

-- Each term stands for one mixed pair in distinct orbits.
-- w contains both Möbius factors and the two median orientations.
structure Pair where
  i : Nat
  j : Nat
  w : Int
def contribution (s : Pair) := 2*s.w*(weight s.i*weight s.j)
def unsignedK (s : Pair) := 2*s.w*(mag s.i*mag s.j)
def opposed (s : Pair) := s.w*flip s.i s.j*(mag s.i*mag s.j)
theorem aggregate (ps : List Pair) :
    (ps.map contribution).sum = (ps.map unsignedK).sum - 4*(ps.map opposed).sum := by
  induction ps with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons,List.sum_cons,contribution,unsignedK,opposed] at *
    have := pairDifference s.i s.j s.w
    grind
#print axioms aggregate
#print axioms chiMul
#print axioms twistEntry
#print axioms negativeIff
#print axioms leak
#print axioms signed72
#print axioms pairDifference
end Garcia.Crt

