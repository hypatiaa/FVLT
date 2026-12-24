import Atlas
namespace AtomAtlas
open Gram900 RouteWitness Matrix
noncomputable section
-- A family may list distinct routes with the same elapsed time.
def route (n : ℕ) (ps : List ℕ) := ps.prod = n ∧ ∀ p ∈ ps, Nat.Prime p
def pairTimes (m : ℕ) (rs : List (List ℕ)) : List ℕ :=
  rs.flatMap fun l => (rs.filter fun r => decide (clock 1 r = clock 1 l + m)).map
    fun _ => clock 1 l
def matrixSum (m : ℕ) (ts : List ℕ) (f : ℕ → ℝ) :=
  (ts.map fun t => gram (f (AtomAtlas.g m t)) (f (AtomAtlas.g m (t+m)))).sum
theorem matrixPSD (m : ℕ) (ts : List ℕ) (f : ℕ → ℝ) :
    (matrixSum m ts f).PosSemidef := by
  induction ts with
  | nil => simpa [matrixSum] using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
  | cons t ts ih =>
    exact (psd _ _).add ih
theorem offDiagonal (m : ℕ) (ts : List ℕ) (f : ℕ → ℝ) :
    matrixSum m ts f 0 1 + matrixSum m ts f 1 0 = cross m ts f := by
  induction ts with
  | nil => simp [matrixSum,cross]
  | cons t ts ih =>
    have e := entries (f (AtomAtlas.g m t)) (f (AtomAtlas.g m (t+m)))
    have a : matrixSum m (t::ts) f = gram (f (AtomAtlas.g m t)) (f (AtomAtlas.g m (t+m))) + matrixSum m ts f := by simp [matrixSum]
    have b : cross m (t::ts) f = term m t f + cross m ts f := by simp [cross]
    rw [a,b,Matrix.add_apply,Matrix.add_apply,e.2.2.1,e.2.2.2,← ih]
    unfold term
    ring

theorem routeCriterion (m : ℕ) (hm : 0 < m) (rs : List (List ℕ)) :
    (∀ f, bounded f → matrixSum m (pairTimes m rs) f 0 1 +
      matrixSum m (pairTimes m rs) f 1 0 < 0) ↔
      4*changes m (pairTimes m rs) < stays m (pairTimes m rs) := by
  simp only [offDiagonal,forcedIff m _ hm]

theorem prepend (a b : ℕ) (ps qs : List ℕ) (p : route a ps) (q : route b qs) :
    route (a*b) (ps++qs) := by
  refine ⟨by rw [List.prod_append,p.1,q.1],?_⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (p.2 t) (q.2 t)

theorem phaseTransport (m : ℕ) (ps l r : List ℕ) (pair : clock 1 r = clock 1 l + m) :
    clock 1 (ps++r) = clock 1 (ps++l) + ps.prod*m := by
  have eq (t : List ℕ) : clock ps.prod t = ps.prod * clock 1 t := by simpa using clockScale ps.prod 1 t
  rw [prefixShift,prefixShift,one_mul,eq r,eq l,pair,mul_add,add_assoc]
#print axioms routeCriterion
#print axioms matrixPSD
#print axioms phaseTransport
end
end AtomAtlas
