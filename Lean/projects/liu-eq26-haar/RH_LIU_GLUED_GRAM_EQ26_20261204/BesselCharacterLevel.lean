import OrbitalActiveTest
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-! Liu §§10.3, 13.2.  The extension of the unipotent character to `UJ`, by zero off `UJ`. -/

namespace LiuOrbitalSupport

variable {G A : Type*} [Group G] [MonoidWithZero A]

def BesselCell (U J : Subgroup G) (g : G) : Prop := ∃ u : U, ∃ j : J, g = (u : G)*j

private noncomputable def cellFactor (U J : Subgroup G) {g : G} (h : BesselCell U J g) : U :=
  Classical.choose h

/-- The specific extension prescribed by Liu, defined by right `J`-invariance on `UJ`. -/
noncomputable def besselCharacter (U J : Subgroup G) (ψ : U →* A) (g : G) : A := by
  classical
  exact if h : BesselCell U J g then ψ (cellFactor U J h) else 0

private theorem character_factors_agree (U J : Subgroup G) (ψ : U →* A)
    (htriv : ∀ u : U, (u : G) ∈ J → ψ u = 1) (u v : U) (j k : J)
    (heq : (u : G)*j = (v : G)*k) : ψ u = ψ v := by
  have hex : (↑(v⁻¹*u : U) : G) = (k : G)*(j : G)⁻¹ := by
    change (v : G)⁻¹ * (u : G) = (k : G) * (j : G)⁻¹
    calc
      (v : G)⁻¹ * (u : G) = (v : G)⁻¹ * ((u : G)*(j : G)) * (j : G)⁻¹ := by group
      _ = (k : G) * (j : G)⁻¹ := by rw [heq]; group
  have hJ : (↑(v⁻¹*u : U) : G) ∈ J := hex ▸ J.mul_mem k.property (J.inv_mem j.property)
  calc
    ψ u = ψ (v * (v⁻¹*u)) := by rw [mul_inv_cancel_left]
    _ = ψ v := by rw [map_mul, htriv _ hJ, mul_one]

theorem besselCharacter_on (U J : Subgroup G) (ψ : U →* A)
    (htriv : ∀ u : U, (u : G) ∈ J → ψ u = 1) (u : U) (j : J) :
    besselCharacter U J ψ ((u : G)*j) = ψ u := by
  classical
  have hx : BesselCell U J ((u : G)*j) := ⟨u, j, rfl⟩
  unfold besselCharacter
  rw [dite_eq_left hx]
  obtain ⟨k, hk⟩ := Classical.choose_spec hx
  exact character_factors_agree U J ψ htriv _ _ k j hk.symm

theorem besselCharacter_off (U J : Subgroup G) (ψ : U →* A) {g : G}
    (hg : ¬ BesselCell U J g) : besselCharacter U J ψ g = 0 := by
  classical
  simp only [besselCharacter, dite_eq_right hg]

theorem besselCharacter_support (U J : Subgroup G) (ψ : U →* A) (g : G)
    (hg : besselCharacter U J ψ g ≠ 0) : ∃ u ∈ U, ∃ j ∈ J, g = u*j := by
  by_contra! h
  apply hg
  apply besselCharacter_off
  rintro ⟨u, j, rfl⟩
  exact h u u.property j j.property rfl

theorem besselCharacter_rightJ (U J : Subgroup G) (ψ : U →* A)
    (htriv : ∀ u : U, (u : G) ∈ J → ψ u = 1) (g j : G) (hj : j ∈ J) :
    besselCharacter U J ψ (g*j) = besselCharacter U J ψ g := by
  by_cases hg : BesselCell U J g
  · obtain ⟨u, k, rfl⟩ := hg
    rw [besselCharacter_on U J ψ htriv u k]
    simpa only [Subgroup.coe_mul, ← mul_assoc] using besselCharacter_on U J ψ htriv u (k*⟨j,hj⟩)
  · have hgj : ¬ BesselCell U J (g*j) := by
      rintro ⟨u, k, heq⟩
      apply hg
      refine ⟨u, k * ⟨j⁻¹, J.inv_mem hj⟩, ?_⟩
      change g = (u : G) * ((k : G) * j⁻¹)
      rw [← mul_assoc, ← heq, mul_inv_cancel_right]
    rw [besselCharacter_off _ _ _ hgj, besselCharacter_off _ _ _ hg]

/-- Moving a left level element through the unipotent factor preserves the extension. The
zero case is part of the proof: normalization transports membership of `UJ` in both directions. -/
theorem besselCharacter_left_level (U J : Subgroup G) (ψ : U →* A)
    (htriv : ∀ u : U, (u : G) ∈ J → ψ u = 1) (k : G) (hk : k ∈ J)
    (hconj : ∀ u : G, k*u*k⁻¹ ∈ U ↔ u ∈ U)
    (hψ : ∀ u : U, ψ ⟨k*(u : G)*k⁻¹, (hconj u).mpr u.property⟩ = ψ u) (g : G) :
    besselCharacter U J ψ (k*g) = besselCharacter U J ψ g := by
  by_cases hg : BesselCell U J g
  · obtain ⟨u, j, rfl⟩ := hg
    let u' : U := ⟨k*(u : G)*k⁻¹, (hconj u).mpr u.property⟩
    let j' : J := ⟨k*(j : G), J.mul_mem hk j.property⟩
    have hkg : k*((u : G)*j) = (u' : G)*j' := by change _ = (k*(u : G)*k⁻¹)*(k*(j : G)); group
    rw [hkg, besselCharacter_on _ _ _ htriv u' j', besselCharacter_on _ _ _ htriv u j]
    exact hψ u
  · have hkg : ¬ BesselCell U J (k*g) := by
      rintro ⟨u, j, heq⟩
      have eq : k*(k⁻¹*(u : G)*k)*k⁻¹ = (u : G) := by group
      have hu : k⁻¹*(u : G)*k ∈ U := (hconj _).mp (eq.symm ▸ u.property)
      apply hg
      refine ⟨⟨_,hu⟩, ⟨k⁻¹*(j : G), J.mul_mem (J.inv_mem hk) j.property⟩, ?_⟩
      change g = (k⁻¹*(u : G)*k)*(k⁻¹*(j : G))
      calc
        g = k⁻¹*(k*g) := by group
        _ = _ := by rw [heq]; group
    rw [besselCharacter_off _ _ _ hkg, besselCharacter_off _ _ _ hg]

/-- The actual finite vector `χ(y c⁻¹)` inherits left level invariance coordinatewise. -/
theorem coordinateBessel_left_level {I : Type*} (U J : Subgroup G) (ψ : U →* A)
    (rep : I → G) (htriv : ∀ u : U, (u : G) ∈ J → ψ u = 1)
    (k : G) (hk : k ∈ J) (hconj : ∀ u : G, k*u*k⁻¹ ∈ U ↔ u ∈ U)
    (hψ : ∀ u : U, ψ ⟨k*(u : G)*k⁻¹, (hconj u).mpr u.property⟩ = ψ u) (g : G) :
    coordinateTest (besselCharacter U J ψ) rep (k*g) =
      coordinateTest (besselCharacter U J ψ) rep g := by
  funext c
  simpa only [coordinateTest, mul_assoc] using
    besselCharacter_left_level U J ψ htriv k hk hconj hψ (g * (rep c)⁻¹)

#print axioms besselCharacter_on
#print axioms besselCharacter_left_level
#print axioms coordinateBessel_left_level

end LiuOrbitalSupport
