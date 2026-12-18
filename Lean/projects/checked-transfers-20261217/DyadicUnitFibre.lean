import DyadicForms
import DyadicLift

/-! The split and unramified dyadic unit fibres, with exact rank-three values. -/

namespace DyadicNormLift

/-- Unchanged across every positive depth in the split model and in any rank. -/
theorem split_unit_density (k j β : ℕ) (hβ : β % 2 = 1) :
    density (splitForm (k := k)) (2 ^ (j + 1)) β = density (splitForm (k := k)) 2 β :=
  density_two_pow _ _ split_expansion split_regular hβ j

/-- Unchanged across every positive depth in the unramified model and in any rank. -/
theorem unramified_unit_density (k j β : ℕ) (hβ : β % 2 = 1) :
    density (unramifiedForm (k := k)) (2 ^ (j + 1)) β =
      density (unramifiedForm (k := k)) 2 β :=
  density_two_pow _ _ unramified_expansion unramified_regular hβ j

private theorem base_density_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : (ι → ℕ) → ℕ) {β : ℕ} (hβ : β % 2 = 1) : density Q 2 β = density Q 2 1 := by
  simp only [density, NormFibre, hβ, show (1 : ℕ) % 2 = 1 from rfl]

set_option maxRecDepth 8192 in
private theorem split_three_base : density (splitForm (k := 3)) 2 1 = 7 / 8 := by
  have h : Fintype.card (NormFibre (splitForm (k := 3)) 2 1) = 28 := by decide +kernel
  norm_num [density, h, Fintype.card_sum]

set_option maxRecDepth 8192 in
private theorem unramified_three_base : density (unramifiedForm (k := 3)) 2 1 = 9 / 8 := by
  have h : Fintype.card (NormFibre (unramifiedForm (k := 3)) 2 1) = 36 := by decide +kernel
  norm_num [density, h, Fintype.card_sum]

/-- Rank-three split unit density with both Haar boxes of mass one. -/
theorem split_rank_three_density (j β : ℕ) (hβ : β % 2 = 1) :
    density (splitForm (k := 3)) (2 ^ (j + 1)) β = 7 / 8 :=
  (split_unit_density 3 j β hβ).trans ((base_density_eq_one _ hβ).trans split_three_base)

/-- Rank-three unramified unit density with both Haar boxes of mass one. -/
theorem unramified_rank_three_density (j β : ℕ) (hβ : β % 2 = 1) :
    density (unramifiedForm (k := 3)) (2 ^ (j + 1)) β = 9 / 8 :=
  (unramified_unit_density 3 j β hβ).trans ((base_density_eq_one _ hβ).trans unramified_three_base)

end DyadicNormLift

#print axioms DyadicNormLift.split_unit_density
#print axioms DyadicNormLift.unramified_unit_density
#print axioms DyadicNormLift.split_rank_three_density
#print axioms DyadicNormLift.unramified_rank_three_density
