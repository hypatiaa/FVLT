import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.MultiplicativeLargeSieveStatement

/-! The upstream multiplicative large sieve in the indexing used by Farey sectors. -/

namespace FareyAnchorSieve

open Finset
noncomputable section

def primitiveEnergy (a : ℕ → ℂ) (Z f : ℕ) : ℝ :=
  ∑ᶠ ξ ∈ {χ : DirichletCharacter ℂ f | χ.IsPrimitive},
    ‖∑ m ∈ Icc 1 Z, a m * ξ (m : ZMod f)‖ ^ 2

theorem primitiveEnergy_nonneg (a : ℕ → ℂ) (Z f : ℕ) :
    0 ≤ primitiveEnergy a Z f := by
  unfold primitiveEnergy
  exact finsum_nonneg fun _ => finsum_nonneg fun _ => sq_nonneg _

theorem primitiveEnergy_prefix_le (a : ℕ → ℂ) (Z Q : ℕ) :
    (∑ f ∈ Icc 1 Q, primitiveEnergy a Z f) ≤
      ((Q : ℝ)^2 + 2 * Real.pi * Z) * ∑ m ∈ Icc 1 Z, ‖a m‖ ^ 2 := by
  classical
  by_cases hQ : Q = 0
  · subst Q
    simp only [show Icc 1 (0 : ℕ) = ∅ by decide, sum_empty]
    positivity
  have hn : 1 ≤ Q := Nat.pos_of_ne_zero hQ
  have hs := GlobalTheory.T.sum_norm_sq_primitive_char_sum_le Q 0 Z a hn
  have hI : Ioc 0 Z = Icc 1 Z := by ext m; simp; omega
  rw [zero_add, hI] at hs
  refine le_of_eq_of_le ?_ hs
  symm
  change (∑ q ∈ range Q, primitiveEnergy a Z (q + 1)) = _
  apply sum_bij (fun q _ => q + 1)
  · intro q hq
    simp only [mem_range] at hq
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x _ y _ e
    omega
  · intro f hf
    obtain ⟨hf₁, hf₂⟩ := mem_Icc.mp hf
    exact ⟨f - 1, mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

end
end FareyAnchorSieve
