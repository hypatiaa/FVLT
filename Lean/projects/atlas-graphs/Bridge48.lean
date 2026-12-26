import MicaPacking48
import Isolated48
open Rewire48 Dilation46 MicaPacking48 PrimePairSwap Isolated48
namespace Bridge48
lemma castWeight {x n : ℕ} (hx : x ∈ MicaPacking48.okSet n) : (weight x : ℝ) = f x := by
  have ho := (Finset.mem_filter.mp hx).2
  have h6 : Nat.Coprime x 6 := ho.2.coprime_dvd_right (by decide)
  simp [weight,f,ho,term,h6]

def asPacking {n : ℕ} (M : FullRewireMatching n) : Packing n where
  left := M.left
  mate := M.mate
  rest := unmatched n M
  inj := M.inj
  dis := M.dis
  fresh := Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)
  partition := Finset.union_sdiff_of_subset (matched_subset_okSet n M)
  opposite := by
    intro x hx
    have h := M.edge x hx
    have e := legalEdge_opp h
    rw [← castWeight h.1,← castWeight h.2.1] at e
    exact_mod_cast e
  swap := by
    intro x hx
    obtain ⟨a,p,q,hp,hq,ha,hb,_⟩ := (M.edge x hx).2.2
    exact ⟨a,p,q,hp,hq,ha,hb⟩

theorem unavoidable (M : FullRewireMatching X) : u ∈ unmatched X M := by
  exact forced (asPacking M)

theorem exactRemainder (n : ℕ) (M : FullRewireMatching n) :
    F n = ↑(∑ x ∈ unmatched n M, weight x) := by
  exact prefixExact (asPacking M)
#print axioms unavoidable
#print axioms exactRemainder
end Bridge48

