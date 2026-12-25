import Late31
import Witness120
open Filter Topology
namespace Neon120
/-- The analytic obligation is an eventual upper bound on the smoothed
energy whenever the original arithmetic ratio is eventually bounded. -/
theorem obstruction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [FirstCountableTopology G]
    (g : G) (P : G → ℝ) (hp : ContinuousAt P 1)
    (x y : List ℝ) (hx : covers kr x) (hy : covers ki y)
    (value : P 1 = 2*(x.sum^2+y.sum^2))
    (q : ℕ → ℝ)
    (transfer : (∀ᶠ n in atTop, q n ≤ 1.27037586) →
      ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, P (g^n) ≤ 1.27037586 + err n) :
    ∀ N : ℕ, ∃ n ≥ N, 1.27037586 < q n := by
  intro N
  by_contra! h
  obtain ⟨err, he, hm⟩ := transfer (eventually_atTop.2 ⟨N,h⟩)
  have hb : 1.27037586 < P 1 := by rw [value]; exact kBound x y hx hy
  obtain ⟨_,_,bad⟩ := Neon31.late g P hp _ hb (fun _ => 1.27037586) err he hm 0
  exact (lt_irrefl _) bad
#print axioms obstruction
end Neon120
