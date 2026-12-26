import Mathlib

namespace Rematch47

theorem coverLower {α : Type} [DecidableEq α] (left right cover : Finset α)
    (mate : α → α) (inj : Set.InjOn mate ↑left) (dis : Disjoint left right)
    (into : ∀ x ∈ left, mate x ∈ right)
    (hit : ∀ x ∈ left, x ∈ cover ∨ mate x ∈ cover) :
    left.card ≤ cover.card := by
  apply Finset.card_le_card_of_injOn (fun x => if x ∈ cover then x else mate x)
  · intro x hx
    change (if x ∈ cover then x else mate x) ∈ cover
    split
    · assumption
    · exact (hit x hx).resolve_left (by assumption)
  · intro x hx y hy eq
    dsimp only at eq
    split_ifs at eq
    · exact eq
    · exact False.elim (Finset.disjoint_left.mp dis hx (eq.symm ▸ into y hy))
    · exact False.elim (Finset.disjoint_left.mp dis hy (eq ▸ into x hx))
    · exact inj hx hy eq

theorem signedResidual {α : Type} [DecidableEq α] (left rest : Finset α)
    (mate : α → α) (w : α → ℤ) (inj : Set.InjOn mate ↑left)
    (dis : Disjoint left (left.image mate))
    (fresh : Disjoint (left ∪ left.image mate) rest)
    (opp : ∀ x ∈ left, w (mate x) = -w x) :
    (∑ x ∈ (left ∪ left.image mate) ∪ rest, w x) = ∑ x ∈ rest, w x := by
  rw [Finset.sum_union fresh, Finset.sum_union dis, Finset.sum_image inj,
    Finset.sum_congr (Eq.refl left) opp, Finset.sum_neg_distrib]
  simp

#print axioms coverLower
#print axioms signedResidual
end Rematch47

