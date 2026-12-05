import OrbitalActiveTest
import OrbitalJointSupport
import UnitTriangularRecovery

/-! The compact support premise in Liu §10.4 follows from his coordinates and compact level. -/

open Set Topology LiuOrbitalStep
open scoped Matrix

namespace LiuOrbitalSupport

variable {R G : Type*} {n m : ℕ} [CommRing R] [StarRing R] [Group G]

private theorem gram_rep_inverse (ρ : G →* WittMatrix R n m)
    (J Jinv : Matrix (Fin m) (Fin m) R) (hJ : Jinv * J = 1)
    (hgram : ∀ g, (ρ g)ᴴ * wittGram J * ρ g = wittGram J) (g : G) :
    wittAdjoint J Jinv (ρ g) = ρ g⁻¹ := by
  apply wittAdjoint_eq_inverse J Jinv hJ _ _ _ (hgram g)
  rw [← map_mul, mul_inv_cancel, map_one]

variable [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] [TopologicalSpace G]

set_option maxHeartbeats 1000000 in
/-- Joint support for the literal `χ(g c⁻¹)` coordinates at a fixed nonzero head.
The hypotheses describe the compact integral subgroup and the Witt realization. -/
theorem exists_compact_bessel_support {I A : Type*} [Zero A]
    (U Jlevel K Lgroup : Subgroup G) (hJK : Jlevel ≤ K) (hK : IsCompact (K : Set G))
    (χ : G → A) (hχ : ∀ g, χ g ≠ 0 → ∃ u ∈ U, ∃ j ∈ Jlevel, g = u * j)
    (representative : I → G) (hrep : ∀ c, representative c ∈ K)
    (ρ : G →* WittMatrix R n m) (hρ : IsClosedEmbedding ρ)
    (J Jinv : Matrix (Fin m) (Fin m) R) (hJ : Jinv * J = 1)
    (hgram : ∀ g, (ρ g)ᴴ * wittGram J * ρ g = wittGram J)
    (p : Fin n → Rˣ) (Q : Square R n) (w : G)
    (hw : ρ w = headMiddle (headDiagonal p) Q 1)
    (hU : ∀ u ∈ U, ∃ b : WittUpper R n m,
      ρ u = b.matrix ∧ LowerUnitriangular b.E ∧ UpperUnitriangular b.A)
    (hL : ∀ l ∈ Lgroup, ∃ d : Matrix (Fin m) (Fin m) R, ρ l = middleOnly d) :
    ∃ C : Set (G × G), IsCompact C ∧ ∀ l ∈ Lgroup, ∀ y,
      coordinateTest χ representative y ≠ 0 →
      coordinateTest χ representative (l * w⁻¹ * y) ≠ 0 → (l,y) ∈ C := by
  obtain ⟨rE, rA, he, ha, hrec⟩ := exists_continuous_unit_triangular_recovery (R := R) n p
  let Kmat : Set (WittMatrix R n m) := ρ '' (K : Set G)
  have hKm : IsCompact Kmat := hK.image hρ.continuous
  obtain ⟨D, hD, hcover⟩ := exists_compact_joint_of_recovery p J Jinv Q Kmat hKm rE rA he ha hrec
  let ρprod : G × G → WittMatrix R n m × WittMatrix R n m := fun q => (ρ q.1, ρ q.2)
  have hρprod : IsClosedEmbedding ρprod := hρ.prodMap hρ
  refine ⟨ρprod ⁻¹' D, hρprod.isCompact_preimage hD, ?_⟩
  intro l hl y hy hly
  obtain ⟨u₁, hu₁, u₂, hu₂, k₁, hk₁, k₂, hk₂, hyEq, -, hratio⟩ :=
    coordinateTest_active_ratio U Jlevel K hJK χ hχ representative hrep w l y hy hly
  obtain ⟨b₁, hb₁, hE, -⟩ := hU u₁ hu₁
  obtain ⟨b₂, hb₂, -, hA⟩ := hU u₂ hu₂
  obtain ⟨S, hS⟩ := hL l⁻¹ (Lgroup.inv_mem hl)
  have hInv (g : G) := gram_rep_inverse ρ J Jinv hJ hgram g
  have hprod : ρ k₁ * wittAdjoint J Jinv (ρ k₂) =
      b₁.matrix * headMiddle (headDiagonal p) Q S * b₂.matrix := by
    rw [hInv, ← map_mul, hratio, map_mul, map_mul, map_mul, hb₁, hb₂, hw, hS,
      mul_assoc b₁.matrix, headMiddle_middleOnly]
  have hG : b₁.matrixᴴ * wittGram J * b₁.matrix = wittGram J := by rw [← hb₁]; exact hgram u₁
  have hlout : ρ l = middleOnly (Jinv * Sᴴ * J) := by
    simpa only [hS, inv_inv, wittAdjoint_middleOnly] using (hInv l⁻¹).symm
  have hyout : ρ y = wittAdjoint J Jinv b₁.matrix * ρ k₁ := by
    rw [hyEq, map_mul, ← hInv, hb₁]
  change (ρ l, ρ y) ∈ D
  rw [hlout, hyout]
  exact hcover _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ b₁ b₂ S hE hA hG hprod

#print axioms exists_compact_bessel_support

end LiuOrbitalSupport
