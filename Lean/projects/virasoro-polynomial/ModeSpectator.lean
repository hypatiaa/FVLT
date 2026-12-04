import PolynomialModes

/-! The unused polynomial variable at label zero is a spectator for all ambient modes. -/
noncomputable section
open Finset MvPolynomial
namespace FVLT.VacuumOperators

private theorem mode_commuting (T : Fock →ₗ[ℚ] Fock)
    (hc : ∀ i, 0 < i → ∀ v, create i (T v) = T (create i v))
    (ha : ∀ i, 0 < i → ∀ v, annihilate i (T v) = T (annihilate i v))
    (z : ℤ) (v : Fock) : mode z (T v) = T (mode z v) := by
  let c := max ((T v).vars.sup id) (v.vars.sup id) + 1
  rw [mode_eq_truncMode z (T v) (c := c) (by dsimp [c]; omega),
    mode_eq_truncMode z v (c := c) (by dsimp [c]; omega)]
  have hp : ∀ i ∈ pairs z.natAbs (fun _ => True), 0 < i ∧ i < z.natAbs := by
    simp [pairs]
  have hm : ∀ i ∈ mixedLabels c z.natAbs (fun _ => True), 0 < i := by
    intro i hi
    exact (mem_Ioo.mp (mem_filter.mp hi).1).1
  unfold truncMode
  split
  · simp only [negativeMode, pairCreation, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, map_add, map_smul, map_sum]
    congr 1
    · congr 1
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := hp i hi
      rw [hc _ (by omega), hc _ hi₁]
    · apply sum_congr rfl
      intro i hi
      have h := hm i hi
      rw [ha _ h, hc _ (by omega)]
  · simp only [positiveMode, pairRemoval, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, map_add, map_smul, map_sum]
    congr 1
    · congr 1
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := hp i hi
      rw [ha _ (by omega), ha _ hi₁]
    · apply sum_congr rfl
      intro i hi
      have h := hm i hi
      rw [ha _ (by omega), hc _ h]

theorem mode_create_zero (m : ℤ) (v : Fock) : mode m (create 0 v) = create 0 (mode m v) := by
  apply mode_commuting
  · intro i _ w
    simp only [create_apply]
    ring
  · intro i hi w
    simp [annihilate_apply, create_apply, pderiv_X_of_ne (Nat.ne_of_gt hi).symm]

theorem mode_deriv_zero (m : ℤ) (v : Fock) : mode m (pderiv 0 v) = pderiv 0 (mode m v) := by
  apply mode_commuting (pderiv 0).toLinearMap
  · intro i hi w
    simp [create_apply, pderiv_X_of_ne (Nat.ne_of_gt hi)]
  · intro i _ w
    simp [annihilate_apply, pderiv_comm i 0]

end FVLT.VacuumOperators
