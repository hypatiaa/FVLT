import FVLT.OrdinalDomain
namespace FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open SetFormula

def pack (s : Finset ℕ) : ℕ := Finset.equivBitIndices.symm s
@[simp] theorem mem_pack (n : ℕ) (s : Finset ℕ) : hfMem n (pack s) ↔ n ∈ s := by
  simp [hfMem,pack]
def duo (x y : ℕ) := pack {x,y}
def pair (x y : ℕ) := duo (duo x x) (duo x y)
@[simp] theorem mem_duo (a x y : ℕ) : hfMem a (duo x y) ↔ a = x ∨ a = y := by
  simp [duo]
theorem duo_inj {x y z : ℕ} (e : duo x y = duo x z) : y = z := by
  have h (a : ℕ) : (a = x ∨ a = y) ↔ (a = x ∨ a = z) := by
    rw [← mem_duo,← mem_duo,e]
  have := h y
  have := h z
  grind

theorem pair_eq (x y u v : ℕ) : pair x y = pair u v ↔ x = u ∧ y = v := by
  constructor
  · intro e
    have hx : hfMem (duo x x) (pair u v) := by rw [← e]; simp [pair]
    have hu : hfMem u (duo x x) := by
      rcases (mem_duo _ _ _).mp hx with h|h <;> rw [h] <;> simp
    have hux := (mem_duo _ _ _).mp hu
    have e' : u = x := hux.elim id id
    subst u
    exact ⟨rfl,duo_inj (duo_inj e)⟩
  · rintro ⟨rfl,rfl⟩; rfl

def edge (g i y : ℕ) := hfMem (pair i y) g
def graph (f : ℕ → ℕ) (n : ℕ) := pack ((Finset.range (n+1)).image fun k => pair (c k) (f k))
theorem edge_graph (f : ℕ → ℕ) (n i y : ℕ) :
    edge (graph f n) i y ↔ ∃ k, k ≤ n ∧ c k = i ∧ f k = y := by
  simp [edge,graph,Finset.mem_image,pair_eq]

def duoF (a x y : ℕ) :=
  let t := a+x+y+1
  allF t (iffF (inside t a) (disj (same t x) (same t y)))
def pairF (a x y : ℕ) :=
  let i := a+x+y+1
  let j := i+1
  SetFormula.some i (SetFormula.some j
    (both (duoF i x x) (both (duoF j x y) (duoF a i j))))
def edgeF (g i y : ℕ) :=
  let t := g+i+y+1
  SetFormula.some t (both (pairF t i y) (inside t g))

variable (ρ : Env) (a x y : ℕ)
@[simp] theorem sDuo : sat ρ (duoF a x y) ↔ ρ a = duo (ρ x) (ρ y) := by
  simp (disch := omega) only [duoF,sAll,sIff,sat,sMem,sEq,Function.update_self,Function.update_of_ne]
  constructor
  · intro h
    exact hf_ext fun z => (h z).trans (mem_duo _ _ _).symm
  · intro h z
    rw [h,mem_duo]
@[simp] theorem sPair : sat ρ (pairF a x y) ↔ ρ a = pair (ρ x) (ρ y) := by
  simp (disch := omega) only [pairF,sat,sBoth,sDuo,Function.update_self,Function.update_of_ne]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩; exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩
@[simp] theorem sEdge : sat ρ (edgeF a x y) ↔ edge (ρ a) (ρ x) (ρ y) := by
  simp (disch := omega) only [edgeF,sat,sBoth,sPair,sMem,Function.update_self,Function.update_of_ne]
  simp [edge]
#print axioms pair_eq
#print axioms edge_graph
#print axioms sEdge
end FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
