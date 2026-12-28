import Lock53
import D53Combined
open Finset ArithmeticFunction D53Combined CommonFibre50 SurvivorBridge Lock53
namespace Bridge53

/-- Orient each edge from negative to positive. Any cross-core edge
may start at a prime, even without restricting its positive partner. -/
theorem combined_obstruction {X y : ℕ} (hx : 2655*2655 ≤ X) (hy : y ≤ X.sqrt)
    (M : DisjointMatching (band X) moebius)
    (orient : ∀ n ∈ M.A, moebius n = -1)
    (rule : ∀ n ∈ M.A, n.Prime ∨ ∃ z ≤ y, core (wheel z) n = core (wheel z) (M.f n)) :
    ((Ioc (X/2655) (X/2654)).filter Nat.Prime).card ≤ M.unmatched.card := by
  have src (n : ℕ) (hb : n ∈ band X) (hl : n ∉ M.unmatched) (hm : moebius n = -1) :
      n ∈ M.A := by
    have ht : n ∈ M.matched := by
      by_contra h
      exact hl (mem_sdiff.mpr ⟨hb,h⟩)
    rcases mem_union.mp ht with h | h
    · exact h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    have hs := M.hsign a ha
    rw [he, hm, orient a ha] at hs
    omega
  apply growing_wheel (f := M.f) hx hy
  constructor
  · intro a ha b hb h
    exact M.hf_inj (src a ha.1 ha.2.1 ha.2.2.1) (src b hb.1 hb.2.1 hb.2.2.1) h
  · intro n hb hl hm hn
    have h := src n hb hl hm
    have hs := M.hsign n h
    exact ⟨M.hf_mem n h,by omega,(rule n h).resolve_left hn⟩
#print axioms combined_obstruction
end Bridge53
