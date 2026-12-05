import BesselCharacterLevel
import WittLevelConjugation
import MixedGramIntegrand

/-! Liu §13.2. Derive both level symmetries of the exact finite orbital tensor from the
marked matrix block and the finite Bessel-character extension. -/

open MeasureTheory MeasureTheory.Measure LiuOrbitalStep
open scoped Matrix

namespace LiuOrbitalSupport

section TensorDefinition

variable {G I : Type*} [Group G] [MeasurableSpace G] [Fintype I]

/-- The actual $V_p(l)$ in the finite residue-pair basis, with the original head density. -/
noncomputable def besselTopTensor (μ : Measure G) (U J : Subgroup G) (ψ : U →* ℂ)
    (rep : I → G) (density : ℝ) (w l : G) : (I × I) → ℂ :=
  orbitalTensor μ (coordinateTest (besselCharacter U J ψ) rep) residueTensor density w l

end TensorDefinition

section WittAction

variable {R G I : Type*} {n m : ℕ} [CommRing R] [StarRing R] [Group G]

/-- Middle-block normalization and preservation of the simple-root sum imply left invariance
of every coordinate of `W_Z`. Here `phase` is the additive character with Liu's marked scale. -/
theorem coordinateBessel_witt_level (ρ : G →* WittMatrix R (n+1) m)
    (U H J : Subgroup G)
    (hU : ∀ u, u ∈ U ↔ ∃ b : WittUpper R (n+1) m,
      ρ u = b.matrix ∧ LowerUnitriangular b.E ∧ UpperUnitriangular b.A)
    (z : Fin m → R)
    (hH : ∀ k ∈ H, ∃ L : Matrix (Fin m) (Fin m) R, ρ k = middleOnly L ∧ L *ᵥ z = z)
    (ψ : U →* ℂ) (phase : R → ℂ)
    (hψ : ∀ u : U, ψ u = phase (simpleRootSum z (ρ u)))
    (htriv : ∀ u : U, (u : G) ∈ J → ψ u = 1) (rep : I → G)
    (k : G) (hk : k ∈ H ⊓ J) (g : G) :
    coordinateTest (besselCharacter U J ψ) rep (k*g) =
      coordinateTest (besselCharacter U J ψ) rep g := by
  obtain ⟨L, hL, hz⟩ := hH k hk.1
  obtain ⟨Linv, hLi, hzi⟩ := hH k⁻¹ (H.inv_mem hk.1)
  obtain ⟨hn, hp⟩ := witt_level_conj ρ U hU z k L Linv hL hLi hz hzi
  apply coordinateBessel_left_level U J ψ rep htriv k hk.2 hn
  intro u
  rw [hψ, hψ]
  exact congrArg phase (hp u u.property)

omit [StarRing R] in
/-- The Weyl head only exchanges the marked isotropic pairs, so it commutes with the
definite middle-block group. The result is in the original group by injectivity. -/
theorem witt_head_commutes_level (ρ : G →* WittMatrix R (n+1) m) (hρ : Function.Injective ρ)
    (w k : G) (P Q : Square R (n+1)) (L : Matrix (Fin m) (Fin m) R)
    (hw : ρ w = headMiddle P Q 1) (hk : ρ k = middleOnly L) : Commute w k := by
  apply hρ
  rw [map_mul, map_mul, hw, hk]
  exact (middleOnly_commutes_head L P Q).symm.eq

variable [MeasurableSpace G] [MeasurableMul G] [Fintype I]

/-- The separately derived left Bessel symmetry and Weyl commutation give both level
translations of the same tensor. The right translation uses the original left Haar measure. -/
theorem besselTopTensor_witt_level (ρ : G →* WittMatrix R (n+1) m) (hρ : Function.Injective ρ)
    (U H J : Subgroup G)
    (hU : ∀ u, u ∈ U ↔ ∃ b : WittUpper R (n+1) m,
      ρ u = b.matrix ∧ LowerUnitriangular b.E ∧ UpperUnitriangular b.A)
    (z : Fin m → R)
    (hH : ∀ k ∈ H, ∃ L : Matrix (Fin m) (Fin m) R, ρ k = middleOnly L ∧ L *ᵥ z = z)
    (ψ : U →* ℂ) (phase : R → ℂ) (hψ : ∀ u : U, ψ u = phase (simpleRootSum z (ρ u)))
    (htriv : ∀ u : U, (u : G) ∈ J → ψ u = 1) (rep : I → G)
    (μ : Measure G) [IsMulLeftInvariant μ] (density : ℝ)
    (w : G) (P Q : Square R (n+1)) (hw : ρ w = headMiddle P Q 1)
    (k : G) (hk : k ∈ H ⊓ J) (l : G) :
    besselTopTensor μ U J ψ rep density w (k*l) = besselTopTensor μ U J ψ rep density w l ∧
    besselTopTensor μ U J ψ rep density w (l*k) = besselTopTensor μ U J ψ rep density w l := by
  have hW := coordinateBessel_witt_level ρ U H J hU z hH ψ phase hψ htriv rep k hk
  obtain ⟨L, hL, -⟩ := hH k hk.1
  have hcomm := witt_head_commutes_level ρ hρ w k P Q L hw hL
  exact ⟨orbitalTensor_left_level μ _ _ density w l k hW,
    orbitalTensor_right_level_of_commute μ _ _ density w l k hcomm hW⟩

#print axioms coordinateBessel_witt_level
#print axioms besselTopTensor_witt_level

end WittAction

end LiuOrbitalSupport
