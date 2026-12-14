import FVLT.PrimeBoundary
import Mathlib.Topology.Sequences

/-! Finite observations record which Boolean patterns occur, without multiplicities. -/
open Set Filter Topology
open scoped Cardinal
namespace FVLT.PrimeBoundary

def observe (s : Finset Nat.Primes) (x : Cube) : s → Bool := fun p => x p.val

def patterns (X : Set Cube) (s : Finset Nat.Primes) : Set (s → Bool) :=
  observe s '' X

/-- For any prescribed finite pattern, one squarefree integer realizes all its bits. -/
theorem realize (s : Finset Nat.Primes) (b : s → Bool) :
    ∃ n : Sq, observe s (bits n) = b := by
  let x : Cube := fun p => if h : p ∈ s then b ⟨p,h⟩ else false
  refine ⟨approximate x s, ?_⟩
  funext p
  change bits (approximate x s) p.val = b p
  rw [matches_window x s p.val p.property]
  simp [x, p.property]

theorem all_patterns {X : Set Cube} (h : range bits ⊆ X) (s : Finset Nat.Primes) :
    patterns X s = univ := by
  apply eq_univ_of_forall
  intro b
  obtain ⟨n, hn⟩ := realize s b
  exact ⟨bits n, h (mem_range_self n), hn⟩

theorem intermediate_agreement {X Y : Set Cube}
    (hx : range bits ⊆ X) (hy : range bits ⊆ Y) :
    patterns X = patterns Y := by
  funext s
  rw [all_patterns hx, all_patterns hy]

theorem same_patterns_different_sizes :
    patterns (range bits) = patterns univ ∧ #(range bits) < #(univ : Set Cube) := by
  refine ⟨intermediate_agreement (Subset.refl _) (subset_univ _), ?_⟩
  rw [squarefree_image_card, Cardinal.mk_univ, cube_card]
  exact Cardinal.aleph0_lt_continuum

/-- A finite pattern surviving in the closure already occurs in the original set. -/
theorem patterns_closure (X : Set Cube) : patterns (closure X) = patterns X := by
  funext s
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    let U : Set Cube := ⋂ p : s, {y : Cube | y p.val = x p.val}
    have ho : IsOpen U := by
      apply isOpen_iInter_of_finite
      intro p
      exact (isOpen_discrete ({x p.val} : Set Bool)).preimage (show Continuous (fun y : Cube => y p.val) from continuous_apply _)
    have hxu : x ∈ U := mem_iInter.mpr fun _ => rfl
    obtain ⟨y,hyu,hy⟩ := mem_closure_iff.mp hx U ho hxu
    exact ⟨y, hy, funext fun p => mem_iInter.mp hyu p⟩
  · exact image_mono subset_closure

/-- Prime windows of increasing numerical cutoff exhaust all primes. -/
def window (n : ℕ) : Finset Nat.Primes := (Finset.range n).subtype Nat.Prime

theorem window_mem {n : ℕ} {p : Nat.Primes} : p ∈ window n ↔ p.val < n :=
  Finset.mem_subtype.trans Finset.mem_range

theorem window_tendsto {u : ℕ → Cube} {x : Cube}
    (h : ∀ n, observe (window n) (u n) = observe (window n) x) :
    Tendsto u atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (p.val + 1)] with n hn
  exact (congrFun (h n) ⟨p,window_mem.mpr hn⟩).symm

theorem closure_iff_observations (X : Set Cube) (x : Cube) :
    x ∈ closure X ↔ ∀ s, observe s x ∈ patterns X s := by
  constructor
  · intro h s
    rw [← patterns_closure X]
    exact ⟨x,h,rfl⟩
  · intro h
    have a : ∀ n, ∃ y ∈ X, observe (window n) y = observe (window n) x :=
      fun n => h (window n)
    choose u hu he using a
    exact seqClosure_subset_closure ⟨u,hu,window_tendsto he⟩

theorem observations_iff_closure (X Y : Set Cube) :
    patterns X = patterns Y ↔ closure X = closure Y := by
  constructor
  · intro h
    ext x
    rw [closure_iff_observations, closure_iff_observations, h]
  · intro h
    rw [← patterns_closure X, ← patterns_closure Y, h]

theorem closed_identifiable {X Y : Set Cube} (hx : IsClosed X) (hy : IsClosed Y) :
    patterns X = patterns Y ↔ X = Y := by
  rw [observations_iff_closure, hx.closure_eq, hy.closure_eq]

end FVLT.PrimeBoundary
#print axioms FVLT.PrimeBoundary.realize
#print axioms FVLT.PrimeBoundary.intermediate_agreement
#print axioms FVLT.PrimeBoundary.same_patterns_different_sizes
#print axioms FVLT.PrimeBoundary.observations_iff_closure
#print axioms FVLT.PrimeBoundary.closed_identifiable
