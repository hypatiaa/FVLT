import Sparse44
open Finset Rect43
open scoped Classical
noncomputable section
namespace Shift44

def bulk (s : Finset ℕ) (g L t : ℕ) (S : Finset ℕ) : ℤ :=
  ∑ r ∈ rows s g L, ∑ u ∈ fiber s g L r,
    ∑ v ∈ (fiber s g L r).erase u with v ∉ near L u S, pairWeight t u * pairWeight t v

theorem split (s : Finset ℕ) (g L t : ℕ) (S : Finset ℕ) :
    rectangles s g L t = short s g L t S + bulk s g L t S := by
  unfold rectangles short bulk off edge
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  exact (sum_filter_add_sum_filter_not _ (fun v => v ∈ near L u S) _).symm

theorem transfer (g L G H : ℕ) (hg : 0 < G*g) (hl : G*g ≤ L)
    (S : ℕ → Finset ℕ) (hs : ∀ t ∈ gaps L g, (S t).card ≤ H)
    (hb : (∑ t ∈ gaps L g, max (bulk (band L g t) g L t (S t)) 0) ≤
      ((G:ℤ)-1-H)*L^5) :
    ((gaps L g).filter fun t => (↑(L^4/(G*g) : ℕ) : ℤ) < |F L g t|).card < G := by
  apply positive_only L g G hg hl
  have h := sparse g L H (Nat.pos_of_mul_pos_left hg) S hs
  have h' := add_le_add h hb
  rw [← sum_add_distrib, show (H:ℤ)*L^5 + ((G:ℤ)-1-H)*L^5 = ((G:ℤ)-1)*L^5 by ring] at h'
  apply le_trans _ h'
  apply sum_le_sum
  intro t _
  rw [split _ _ _ _ (S t)]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))
#print axioms split
#print axioms transfer
end Shift44
