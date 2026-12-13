import FVLT.HFIteration
namespace FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open SetFormula

/-! Pure membership and logical equality, with no constants or new relations.
The walk for multiplication invokes the graph of addition as its step. -/
def addF (x y z : ℕ) := walkF (fun _ => succF) x x y z
def addR (x y z : ℕ) := walk (fun _ => successor) x x y z
def mulF (x y z : ℕ) :=
  let t := x+y+z+1
  SetFormula.some t (both (zeroF t) (walkF addF x t y z))

theorem sAddR (ρ : Env) (i j k : ℕ) : sat ρ (addF i j k) ↔ addR (ρ i) (ρ j) (ρ k) :=
  sWalk _ (fun _ => successor) (fun v _ a b => sSucc v a b) ρ i i j k

theorem addR_c (a b z : ℕ) : addR (c a) (c b) z ↔ z = c (a+b) := by
  exact walk_correct (fun _ => successor) (c a) (fun n => c (a+n))
    (fun k u => successor_c (a+k) u) b z

theorem sMulR (ρ : Env) (i j k : ℕ) :
    sat ρ (mulF i j k) ↔ walk addR (ρ i) 0 (ρ j) (ρ k) := by
  simp (disch := omega) only [mulF,sat,sBoth,sZero,sWalk addF addR sAddR,
    Function.update_self,Function.update_of_ne]
  simp

theorem mulR_c (a b z : ℕ) : walk addR (c a) 0 (c b) z ↔ z = c (a*b) := by
  have h := walk_correct addR (c a) (fun n => c (a*n))
    (fun k u => by rw [addR_c, Nat.mul_succ, Nat.add_comm a]) b z
  simpa only [Nat.mul_zero, c, ordinalCode] using h

theorem add_iff (ρ : Env) (i j k a b : ℕ) (hi : ρ i = c a) (hj : ρ j = c b) :
    sat ρ (addF i j k) ↔ ρ k = c (a+b) := by rw [sAddR,hi,hj,addR_c]
theorem mul_iff (ρ : Env) (i j k a b : ℕ) (hi : ρ i = c a) (hj : ρ j = c b) :
    sat ρ (mulF i j k) ↔ ρ k = c (a*b) := by rw [sMulR,hi,hj,mulR_c]

def coded (v : ℕ → ℕ) : Env := fun i => c (v i)
theorem plus_sat (v : ℕ → ℕ) (i j k : ℕ) :
    sat (coded v) (addF i j k) ↔ v i + v j = v k := by
  rw [add_iff (coded v) i j k (v i) (v j) rfl rfl]
  exact ordinalCode_injective.eq_iff.trans eq_comm
theorem times_sat (v : ℕ → ℕ) (i j k : ℕ) :
    sat (coded v) (mulF i j k) ↔ v i * v j = v k := by
  rw [mul_iff (coded v) i j k (v i) (v j) rfl rfl]
  exact ordinalCode_injective.eq_iff.trans eq_comm

def numF (i : ℕ) : ℕ → SetFormula
  | 0 => zeroF i
  | n+1 => SetFormula.some (i+1) (both (numF (i+1) n) (succF (i+1) i))

theorem num_iff (ρ : Env) (i n : ℕ) : sat ρ (numF i n) ↔ ρ i = c n := by
  induction n generalizing ρ i with
  | zero => exact sZero ρ i
  | succ n ih =>
    simp (disch := omega) only [numF,sat,sBoth,ih,sSucc,Function.update_self,Function.update_of_ne]
    simp [successor_c]

/-- The valuation identity needed at an arithmetic existential. -/
theorem coded_update (v : ℕ → ℕ) (i n : ℕ) :
    Function.update (coded v) i (c n) = coded (Function.update v i n) := by
  funext j
  by_cases e : j = i <;> simp [coded,e]

theorem guard_sat (v : ℕ → ℕ) (i : ℕ) (p : SetFormula) :
    sat (coded v) (SetFormula.some i (both (ordF i) p)) ↔
      ∃ n, sat (coded (Function.update v i n)) p := by
  simp only [sat,sBoth,sOrd,Function.update_self]
  constructor
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    exact ⟨n,by rwa [← coded_update]⟩
  · rintro ⟨n,h⟩
    exact ⟨c n,⟨n,rfl⟩,by rwa [coded_update]⟩

#print axioms add_iff
#print axioms mul_iff
#print axioms plus_sat
#print axioms times_sat
#print axioms num_iff
#print axioms guard_sat
end FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
