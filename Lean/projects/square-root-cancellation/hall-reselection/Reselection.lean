import DualHallCut

/-! Compare cut deficits as the admissible radius increases at one cutoff. -/

namespace FVLT.HallReselection

open Finset
open FVLT.DualHallCut (deficit)

variable {P N : Type*} [DecidableEq N]

/-- The distinct targets added to the neighborhood of a fixed cut. -/
def gain (old wider : P → Finset N) (A : Finset P) : ℤ :=
  ((A.biUnion wider \ A.biUnion old).card : ℤ)

theorem deficit_sub_gain (old wider : P → Finset N)
    (h : ∀ p, old p ⊆ wider p) (A : Finset P) :
    deficit wider A = deficit old A - gain old wider A := by
  have hsub : A.biUnion old ⊆ A.biUnion wider := by
    intro y hy
    obtain ⟨p, hp, hy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨p, hp, h p hy⟩
  have hsize := card_sdiff_add_card_inter (A.biUnion wider) (A.biUnion old)
  rw [inter_eq_right.mpr hsub] at hsize
  unfold deficit gain
  omega

theorem reselection_eq (old wider : P → Finset N)
    (h : ∀ p, old p ⊆ wider p) (A₀ A : Finset P) :
    deficit wider A - deficit wider A₀ =
      gain old wider A₀ - gain old wider A -
        (deficit old A₀ - deficit old A) := by
  rw [deficit_sub_gain old wider h A, deficit_sub_gain old wider h A₀]
  omega

theorem reselection_le_gain_difference (old wider : P → Finset N)
    (h : ∀ p, old p ⊆ wider p) (A₀ A : Finset P)
    (hmax : ∀ Q, deficit old Q ≤ deficit old A₀) :
    deficit wider A - deficit wider A₀ ≤ gain old wider A₀ - gain old wider A := by
  have hA := hmax A
  rw [reselection_eq old wider h A₀ A]
  omega

/-- An exact criterion for the wider cut cap relative to the frozen cut.
Competitors may spend their initial deficit gap once. -/
theorem wide_cut_bound_iff_competitor_gain (old wider : P → Finset N)
    (h : ∀ p, old p ⊆ wider p) (A₀ : Finset P) (slack : ℤ) :
    (∀ A, deficit wider A ≤ deficit wider A₀ + slack) ↔
      ∀ A, gain old wider A₀ - gain old wider A ≤
        slack + (deficit old A₀ - deficit old A) := by
  constructor <;> intro hcap A
  · have hA := hcap A
    have heq := reselection_eq old wider h A₀ A
    omega
  · have hA := hcap A
    have heq := reselection_eq old wider h A₀ A
    omega

/-- Enlarging the neighborhood preserves an already proved forward cut cap. -/
theorem cut_cap_monotone (old wider : P → Finset N)
    (h : ∀ p, old p ⊆ wider p) (cap : ℤ)
    (hcap : ∀ A, deficit old A ≤ cap) :
    ∀ A, deficit wider A ≤ cap := by
  intro A
  rw [deficit_sub_gain old wider h A]
  have hA := hcap A
  have hg : 0 ≤ gain old wider A := by unfold gain; positivity
  omega

#print axioms deficit_sub_gain
#print axioms reselection_eq
#print axioms reselection_le_gain_difference
#print axioms wide_cut_bound_iff_competitor_gain
#print axioms cut_cap_monotone

end FVLT.HallReselection
