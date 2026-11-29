import FVLTCoprimeProductV1
import Mathlib.Combinatorics.SimpleGraph.Prod

/-! Coprime product as an actual graph isomorphism, and additive unit distance. -/
namespace FVLT.CoprimeHasseV1
open DivisorAtlasV1 CoprimeProductV1 HasseGraphV1 HasseDistanceV1 OmegaV1

def productGraphIso {A B : ℕ} [NeZero A] [NeZero B] (h : Nat.Coprime A B) :
    graph (A*B) ≃g (graph A).boxProd (graph B) where
  toEquiv := (productOrderIso h).toEquiv
  map_rel_iff' := by
    intro d e
    exact (adjacent_split_iff h d e).symm

theorem rank_merge {A B : ℕ} [NeZero A] [NeZero B]
    (d : Divisor A × Divisor B) : rank (merge d) = rank d.1 + rank d.2 := by
  exact omega_mul (divisor_ne_zero (NeZero.ne A) d.1)
    (divisor_ne_zero (NeZero.ne B) d.2)

theorem rank_split {A B : ℕ} [NeZero A] [NeZero B] (h : Nat.Coprime A B)
    (d : Divisor (A*B)) : rank d = rank (split d).1 + rank (split d).2 := by
  simpa only [merge_split h] using rank_merge (split d)

theorem unit_distance_split {A B : ℕ} [NeZero A] [NeZero B] (h : Nat.Coprime A B)
    (d : Divisor (A*B)) :
    (graph (A*B)).dist ⊥ d =
      (graph A).dist ⊥ (split d).1 + (graph B).dist ⊥ (split d).2 := by
  simp only [distance_from_unit]
  exact rank_split h d

theorem vertex_count {A B : ℕ} [NeZero A] [NeZero B] (h : Nat.Coprime A B) :
    Fintype.card (Divisor (A*B)) = Fintype.card (Divisor A)*Fintype.card (Divisor B) := by
  rw [Fintype.card_congr (productOrderIso h).toEquiv,Fintype.card_prod]

def basisComplementIso : Divisor 720720 ≃o Divisor 720 × Divisor 1001 :=
  productOrderIso (by decide : Nat.Coprime 720 1001)

set_option maxRecDepth 4096 in
theorem fused_vertex_count : Fintype.card (Divisor 720720) = 240 := by
  rw [vertex_count (by decide : Nat.Coprime 720 1001)]
  rw [AtomLatticeV1.card_divisor,AtomLatticeV1.card_divisor]
  decide

end FVLT.CoprimeHasseV1
