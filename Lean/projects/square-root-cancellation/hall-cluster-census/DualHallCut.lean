import Policy3BandHall

/-! A forward extremal Hall cut determines an exact reverse cut. -/

namespace FVLT.DualHallCut

open Finset

variable {P N : Type*} [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N]

def transpose (neighbor : P → Finset N) (n : N) : Finset P :=
  univ.filter (fun p => n ∈ neighbor p)

def deficit {α β : Type*} [DecidableEq β] (neighbor : α → Finset β)
    (A : Finset α) : ℤ :=
  (A.card : ℤ) - ((A.biUnion neighbor).card : ℤ)

theorem transpose_involution (neighbor : P → Finset N) :
    transpose (transpose neighbor) = neighbor := by
  funext p
  ext n
  simp [transpose]

theorem reverse_neighbors_le_complement (neighbor : P → Finset N) (A : Finset P) :
    ((A.biUnion neighbor)ᶜ).biUnion (transpose neighbor) ⊆ Aᶜ := by
  intro p hp
  obtain ⟨n, hn, hnp⟩ := mem_biUnion.mp hp
  apply mem_compl.mpr
  intro hA
  exact (mem_compl.mp hn) (mem_biUnion.mpr ⟨p, hA, (mem_filter.mp hnp).2⟩)

theorem complementary_deficit_ge (neighbor : P → Finset N) (A : Finset P) :
    deficit neighbor A + (Fintype.card N : ℤ) - Fintype.card P ≤
      deficit (transpose neighbor) (A.biUnion neighbor)ᶜ := by
  have hs := card_le_card (reverse_neighbors_le_complement neighbor A)
  rw [card_compl] at hs
  have hp : A.card ≤ Fintype.card P := card_le_univ _
  have hn : (A.biUnion neighbor).card ≤ Fintype.card N := card_le_univ _
  unfold deficit
  rw [card_compl]
  omega

theorem reverse_deficit_le (neighbor : P → Finset N) (K : ℤ)
    (h : ∀ A, deficit neighbor A ≤ K) (B : Finset N) :
    deficit (transpose neighbor) B ≤ K + (Fintype.card N : ℤ) - Fintype.card P := by
  have hrev := complementary_deficit_ge (transpose neighbor) B
  rw [transpose_involution] at hrev
  have hupper := h (B.biUnion (transpose neighbor))ᶜ
  omega

/-- At an extremal forward cut the complementary reverse cut is extremal,
and the complement describes its entire reverse supply. -/
theorem exact_reverse_cut (neighbor : P → Finset N) (A : Finset P)
    (hmax : ∀ Q, deficit neighbor Q ≤ deficit neighbor A) :
    deficit (transpose neighbor) (A.biUnion neighbor)ᶜ =
        deficit neighbor A + (Fintype.card N : ℤ) - Fintype.card P ∧
    ((A.biUnion neighbor)ᶜ).biUnion (transpose neighbor) = Aᶜ := by
  have heq := le_antisymm
    (reverse_deficit_le neighbor _ hmax (A.biUnion neighbor)ᶜ)
    (complementary_deficit_ge neighbor A)
  refine ⟨heq, eq_of_subset_of_card_le (reverse_neighbors_le_complement neighbor A) ?_⟩
  have hp : A.card ≤ Fintype.card P := card_le_univ _
  have hn : (A.biUnion neighbor).card ≤ Fintype.card N := card_le_univ _
  unfold deficit at heq
  rw [card_compl] at heq ⊢
  omega

#print axioms exact_reverse_cut

end FVLT.DualHallCut

namespace FVLT.Policy3BandHall

open Finset DualHallCut

theorem transpose_positiveNeighbors (X : ℕ) :
    transpose (positiveNeighbors X) = negativeNeighbors X := by
  funext n
  ext p
  simpa only [transpose, mem_filter, mem_univ, true_and] using
    (mem_negativeNeighbors_iff (p := p) (n := n)).symm

theorem exact_reverse_policy3_cut (X : ℕ) (A : Finset (Fin (positives X).length))
    (hmax : ∀ Q, deficit (positiveNeighbors X) Q ≤ deficit (positiveNeighbors X) A) :
    deficit (negativeNeighbors X) (A.biUnion (positiveNeighbors X))ᶜ =
      deficit (positiveNeighbors X) A + ((negatives X).length : ℤ) - (positives X).length ∧
    ((A.biUnion (positiveNeighbors X))ᶜ).biUnion (negativeNeighbors X) = Aᶜ := by
  simpa only [transpose_positiveNeighbors, Fintype.card_fin] using
    exact_reverse_cut (positiveNeighbors X) A hmax

theorem hallCap_iff_positive_cuts (X k : ℕ) :
    HallCap X k ↔ ∀ A : Finset (Fin (positives X).length),
      deficit (positiveNeighbors X) A +
        max 0 (((negatives X).length : ℤ) - (positives X).length) ≤ k := by
  constructor
  · intro h A
    have hp := h.1 A
    have hn := h.2 (A.biUnion (positiveNeighbors X))ᶜ
    have hdual := complementary_deficit_ge (positiveNeighbors X) A
    rw [transpose_positiveNeighbors, Fintype.card_fin, Fintype.card_fin] at hdual
    unfold deficit at hdual ⊢
    omega
  · intro h
    refine ⟨fun A => ?_, fun B => ?_⟩
    · have hh := h A
      unfold deficit at hh
      omega
    · have hh := h (B.biUnion (negativeNeighbors X))ᶜ
      have hdual := complementary_deficit_ge (transpose (positiveNeighbors X)) B
      rw [transpose_involution, transpose_positiveNeighbors, Fintype.card_fin,
        Fintype.card_fin] at hdual
      unfold deficit at hdual hh
      omega

#print axioms exact_reverse_policy3_cut
#print axioms hallCap_iff_positive_cuts

end FVLT.Policy3BandHall
