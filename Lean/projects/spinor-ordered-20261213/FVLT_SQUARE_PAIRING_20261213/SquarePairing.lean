import Projection

/-! Cross-cofactor pairing after FVLT's width-two transfer. Each slot retains
its own residual. No imbalance or external target is used to choose a match. -/
namespace FVLT.SquarePairing
open ClippedFaces720720 CofactorLift Windows SquarefreeBandClip Finset
local notation "μ" => ArithmeticFunction.moebius
abbrev Row := Vertex → ℤ
abbrev Edge := Vertex × Vertex

def rows (X : ℕ) : Row := fun v =>
  ∑ m ∈ coreIndices X 5005, if active X m v then μ (m * divisor v) else 0
def mass (f : Row) := ∑ v, |f v|
def net (f : Row) := ∑ v, f v

theorem rows_project (X n : ℕ) :
    net (rows X) = (∑ m ∈ coreIndices X 5005, project X n n m * signal X m) 0 15 := by
  simp only [net, rows, project, ↓reduceIte, Matrix.sum_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have h := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hm).2.2).2
  exact (carrier_exact X m h).symm

/-- A common cofactor cannot contribute to two adjacent prime rows. -/
theorem different_core (X m k : ℕ) (u v : Vertex) (i : Color)
    (e : crystalF i u = some v) (a : active X m u) (b : active X k v) : m ≠ k := by
  rintro rfl
  exact no_crystal_edge_in_clip a b e

def takePair (a b : ℤ) := min (max 0 a) (max 0 (-b)) - min (max 0 b) (max 0 (-a))
def update (f : Row) (e : Edge) : Row := fun x =>
  let t := takePair (f e.1) (f e.2)
  f x - (if x = e.1 then t else 0) + (if x = e.2 then t else 0)

theorem local_cancel (a b : ℤ) :
    let t := takePair a b
    |a-t| = |a| - |t| ∧ |b+t| = |b| - |t| ∧ |a-t| + |b+t| = |a+b| := by
  simp only [takePair, abs_eq_max_neg]
  omega

theorem net_update (f : Row) (e : Edge) : net (update f e) = net f := by
  simp only [net, update, sum_add_distrib, sum_sub_distrib]
  simp

theorem mass_update (f : Row) (e : Edge) :
    mass (update f e) = mass f - 2 * |takePair (f e.1) (f e.2)| := by
  rcases e with ⟨u,v⟩
  let t := takePair (f u) (f v)
  have h := local_cancel (f u) (f v)
  have hp (x : Vertex) : |update f (u,v) x| =
      |f x| - (if x = u then |t| else 0) - (if x = v then |t| else 0) := by
    by_cases he : u = v
    · subst v
      simp [t, update,takePair]
    by_cases hu : x = u
    · subst x
      simpa [update,he,t] using h.1
    by_cases hv : x = v
    · subst x
      simpa [update,hu,t] using h.2.1
    simp [update,hu,hv]
  simp only [mass, hp, sum_sub_distrib]
  simp [t,two_mul,sub_sub]

def pass : List Edge → Row → Row
  | [],f => f
  | e::es,f => pass es (update f e)

def pairs : List Edge → Row → ℤ
  | [],_ => 0
  | e::es,f => |takePair (f e.1) (f e.2)| + pairs es (update f e)

theorem account (es : List Edge) (f : Row) :
    net (pass es f) = net f ∧ mass (pass es f) + 2 * pairs es f = mass f := by
  induction es generalizing f with
  | nil => simp [pass,pairs]
  | cons e es ih =>
    obtain ⟨hn,hm⟩ := ih (update f e)
    rw [mass_update] at hm
    simp only [pass,pairs,hn,net_update,true_and]
    omega

def sweep : List Edge :=
  [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),
   (0,2),(1,3),(4,6),(5,7),(8,10),(9,11),(12,14),(13,15),
   (0,4),(1,5),(2,6),(3,7),(8,12),(9,13),(10,14),(11,15),
   (0,8),(1,9),(2,10),(3,11),(4,12),(5,13),(6,14),(7,15)]

theorem legal : ∀ e ∈ sweep, ∃ i : Color, crystalF i e.1 = some e.2 := by decide +kernel

theorem sweep_bound (X n : ℕ) :
    net (pass sweep (rows X)) =
      (∑ m ∈ coreIndices X 5005, project X n n m * signal X m) 0 15 ∧
    |∑ q ∈ band X, μ q| ≤ mass (pass sweep (rows X)) ∧
    mass (pass sweep (rows X)) + 2 * pairs sweep (rows X) = mass (rows X) := by
  obtain ⟨hn,hm⟩ := account sweep (rows X)
  have e := hn.trans (rows_project X n)
  refine ⟨e,?_,hm⟩
  rw [project_band] at e
  rw [← e]
  exact Finset.abs_sum_le_sum_abs _ _

#print axioms rows_project
#print axioms different_core
#print axioms local_cancel
#print axioms mass_update
#print axioms account
#print axioms legal
#print axioms sweep_bound
end FVLT.SquarePairing
