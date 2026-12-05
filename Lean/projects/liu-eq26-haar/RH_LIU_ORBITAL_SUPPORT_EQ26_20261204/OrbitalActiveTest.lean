import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-! Liu §§10.3–10.4. The support of `χ` on `UJ` supplies the two compact-level factors. -/

namespace LiuOrbitalSupport

section ActiveTest

variable {G I A : Type*} [Group G] [Zero A]

/-- The `c` coordinate of `W_Z(g)` in the finite `Z/J` basis. -/
def coordinateTest (χ : G → A) (representative : I → G) (g : G) (c : I) : A :=
  χ (g * (representative c)⁻¹)

/-- A nonzero coordinate gives `g ∈ U K_T` directly from `supp χ ⊆ UJ` and `Z ⊆ K_T`. -/
theorem coordinateTest_nonzero_factor (U J K : Subgroup G) (hJK : J ≤ K)
    (χ : G → A) (hχ : ∀ g, χ g ≠ 0 → ∃ u ∈ U, ∃ j ∈ J, g = u * j)
    (representative : I → G) (hrep : ∀ c, representative c ∈ K) (g : G)
    (hg : coordinateTest χ representative g ≠ 0) : ∃ u ∈ U, ∃ k ∈ K, g = u * k := by
  classical
  have h : ∃ c, χ (g * (representative c)⁻¹) ≠ 0 := by
    by_contra! h
    exact hg (funext h)
  obtain ⟨c, hc⟩ := h
  obtain ⟨u, hu, j, hj, heq⟩ := hχ _ hc
  refine ⟨u, hu, j * representative c, K.mul_mem (hJK hj) (hrep c), ?_⟩
  calc
    g = (g * (representative c)⁻¹) * representative c := by group
    _ = u * (j * representative c) := by rw [heq, mul_assoc]

theorem compact_level_ratio {u₁ u₂ k₁ k₂ w l y : G}
    (h₁ : y = u₁⁻¹ * k₁) (h₂ : l * w⁻¹ * y = u₂ * k₂) :
    k₁ * k₂⁻¹ = u₁ * w * l⁻¹ * u₂ := by
  calc
    k₁ * k₂⁻¹ = u₁ * y * k₂⁻¹ := by rw [h₁]; group
    _ = u₁ * w * l⁻¹ * (l * w⁻¹ * y) * k₂⁻¹ := by group
    _ = u₁ * w * l⁻¹ * u₂ := by rw [h₂]; group

/-- The two nonzero Bessel test values supply Liu's exact double coset equation. -/
theorem coordinateTest_active_ratio (U J K : Subgroup G) (hJK : J ≤ K)
    (χ : G → A) (hχ : ∀ g, χ g ≠ 0 → ∃ u ∈ U, ∃ j ∈ J, g = u * j)
    (representative : I → G) (hrep : ∀ c, representative c ∈ K) (w l y : G)
    (hy : coordinateTest χ representative y ≠ 0)
    (hly : coordinateTest χ representative (l * w⁻¹ * y) ≠ 0) :
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, ∃ k₁ ∈ K, ∃ k₂ ∈ K,
      y = u₁⁻¹ * k₁ ∧ l * w⁻¹ * y = u₂ * k₂ ∧ k₁ * k₂⁻¹ = u₁ * w * l⁻¹ * u₂ := by
  obtain ⟨u, hu, k₁, hk₁, hy₁⟩ := coordinateTest_nonzero_factor U J K hJK χ hχ representative hrep y hy
  obtain ⟨u₂, hu₂, k₂, hk₂, hy₂⟩ :=
    coordinateTest_nonzero_factor U J K hJK χ hχ representative hrep _ hly
  have hy' : y = (u⁻¹)⁻¹ * k₁ := by simpa only [inv_inv] using hy₁
  exact ⟨u⁻¹, U.inv_mem hu, u₂, hu₂, k₁, hk₁, k₂, hk₂, hy', hy₂, compact_level_ratio hy' hy₂⟩

#print axioms coordinateTest_nonzero_factor
#print axioms coordinateTest_active_ratio

end ActiveTest

end LiuOrbitalSupport
