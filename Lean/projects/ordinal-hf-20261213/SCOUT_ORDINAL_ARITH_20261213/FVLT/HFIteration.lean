import FVLT.HFRelation
namespace FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open SetFormula

/-- A backwards recursion certificate. We do not need arbitrary witnesses
to be functional outside the chain ending at the requested ordinal. -/
def walk (step : ℕ → ℕ → ℕ → Prop) (x start y z : ℕ) : Prop :=
  ∃ g, edge g y z ∧ ∀ i u, edge g i u →
    (i = 0 ∧ u = start) ∨ ∃ j v, successor j i ∧ edge g j v ∧ step x v u

def walkF (step : ℕ → ℕ → ℕ → SetFormula) (x start y z : ℕ) : SetFormula :=
  let g := x+start+y+z+1
  let i := g+1
  let u := g+2
  let j := g+3
  let v := g+4
  SetFormula.some g (both (edgeF g y z)
    (allF i (allF u (impl (edgeF g i u)
      (disj (both (zeroF i) (same u start))
        (SetFormula.some j (SetFormula.some v (both (succF j i)
          (both (edgeF g j v) (step x v u))))))))))

set_option maxHeartbeats 1200000 in
theorem sWalk (f : ℕ → ℕ → ℕ → SetFormula) (R : ℕ → ℕ → ℕ → Prop)
    (h : ∀ (ρ : Env) a b d, sat ρ (f a b d) ↔ R (ρ a) (ρ b) (ρ d))
    (ρ : Env) (x start y z : ℕ) :
    sat ρ (walkF f x start y z) ↔ walk R (ρ x) (ρ start) (ρ y) (ρ z) := by
  simp (disch := omega) only [walkF,sat,sAll,sBoth,sImpl,sEdge,sZero,sEq,sSucc,h,
    Function.update_self,Function.update_of_ne,walk]

theorem walk_correct (R : ℕ → ℕ → ℕ → Prop) (x : ℕ) (f : ℕ → ℕ)
    (hr : ∀ k u, R x (f k) u ↔ u = f (k+1)) (n z : ℕ) :
    walk R x (f 0) (c n) z ↔ z = f n := by
  constructor
  · rintro ⟨g,he,hw⟩
    induction n generalizing z with
    | zero =>
      rcases hw _ _ he with h|⟨j,v,hj,_,_⟩
      · exact h.2
      · exact (hfMem_zero j ((hj j).mpr (Or.inr rfl))).elim
    | succ n ih =>
      rcases hw _ _ he with h|⟨j,v,hj,hv,hu⟩
      · have hh := ordinalCode_injective (show c (n+1) = c 0 from h.1)
        omega
      · obtain ⟨k,_,rfl⟩ := (hfMem_ordinalCode _ _).mp ((hj j).mpr (Or.inr rfl))
        have e := ordinalCode_injective ((successor_c k _).mp hj)
        have ek : k = n := by omega
        subst k
        rw [ih _ hv] at hu
        exact (hr n z).mp hu
  · rintro rfl
    refine ⟨graph f n,(edge_graph _ _ _ _).mpr ⟨n,le_rfl,rfl,rfl⟩,?_⟩
    intro i u he
    obtain ⟨k,hk,rfl,rfl⟩ := (edge_graph _ _ _ _).mp he
    cases k with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ k =>
      exact Or.inr ⟨c k,f k,(successor_c k _).mpr rfl,
        (edge_graph _ _ _ _).mpr ⟨k,by omega,rfl,rfl⟩,(hr k _).mpr rfl⟩

#print axioms sWalk
#print axioms walk_correct
end FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
