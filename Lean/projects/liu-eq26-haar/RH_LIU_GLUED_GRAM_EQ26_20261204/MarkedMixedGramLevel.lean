import BesselTensorLevel
import MixedGramIntegrand
import OrbitalBesselTensor

/-! Liu §13.2.2: the actual common-entry expression, with the Haar tensor at each head and
the product of real-place Gram pairings. Both `H ∩ J` translations are derived in Witt coordinates. -/

open Set Topology MeasureTheory MeasureTheory.Measure LiuOrbitalStep
open scoped Matrix

namespace LiuOrbitalSupport

section Definition

variable {P I G Places : Type*} {D : Places → Type*}
  [Fintype P] [Fintype I] [Group G] [MeasurableSpace G]
  [Fintype Places] [DecidableEq Places] [∀ v, Fintype (D v)]

/-- The local amplitude `Aₚ` multiplies the real terminal orbital vector before forming the
product of the real-place Gram pairings. -/
def scaleRealHeads (amplitude : Places → P → ℝ) (terminal : ∀ v, P → D v → ℂ) :
    ∀ v, P → D v → ℂ := fun v p i => (amplitude v p : ℂ) * terminal v p i

/-- `realHead` consists of the orthonormal coordinates of the real terminal vectors,
including the local scale. The finite vector is the integral of `χ(yc⁻¹) ⊗ χ(lw⁻¹yc⁻¹)*`. -/
noncomputable def markedMixedGram (realHead : ∀ v, P → D v → ℂ)
    (μ : Measure G) (U J : Subgroup G) (ψ : U →* ℂ) (rep : I → G)
    (density : P → ℝ) (w : P → G) (l : G) : ℝ :=
  mixedGramIntegrand (archProductVector realHead)
    (fun p => besselTopTensor μ U J ψ rep (density p) (w p)) l

theorem markedMixedGram_eq (realHead : ∀ v, P → D v → ℂ)
    (μ : Measure G) (U J : Subgroup G) (ψ : U →* ℂ) (rep : I → G)
    (density : P → ℝ) (w : P → G) (l : G) :
    markedMixedGram realHead μ U J ψ rep density w l =
      (∑ p, ∑ p', (∏ v, residueInner (realHead v p) (realHead v p')) *
        residueInner (besselTopTensor μ U J ψ rep (density p) (w p) l)
          (besselTopTensor μ U J ψ rep (density p') (w p') l)).re :=
  mixedGramIntegrand_realPlaces realHead _ l

theorem markedMixedGram_nonneg (realHead : ∀ v, P → D v → ℂ)
    (μ : Measure G) (U J : Subgroup G) (ψ : U →* ℂ) (rep : I → G)
    (density : P → ℝ) (w : P → G) (l : G) :
    0 ≤ markedMixedGram realHead μ U J ψ rep density w l :=
  mixedGramIntegrand_nonneg _ _ l

private theorem residueInner_euclidean {D₀ : Type*} [Fintype D₀] (a b : D₀ → ℂ) :
    residueInner a b = inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ D₀)
      (WithLp.toLp 2 b) := by
  rw [EuclideanSpace.inner_toLp_toLp]
  unfold residueInner
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Independence of the real-place representative when every head is transported by the same
unitary at that place, as in §13.2.2. This input is an identity of vectors; equality of Gram
matrices and of the mixed integrand are conclusions. -/
theorem markedMixedGram_common_real_unitary (realHead realHead' : ∀ v, P → D v → ℂ)
    (T : ∀ v, EuclideanSpace ℂ (D v) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (D v))
    (hT : ∀ v p, WithLp.toLp 2 (realHead' v p) = T v (WithLp.toLp 2 (realHead v p)))
    (μ : Measure G) (U J : Subgroup G) (ψ : U →* ℂ) (rep : I → G)
    (density : P → ℝ) (w : P → G) (l : G) :
    markedMixedGram realHead' μ U J ψ rep density w l =
      markedMixedGram realHead μ U J ψ rep density w l := by
  have eq (v : Places) (p p' : P) :
      residueInner (realHead' v p) (realHead' v p') = residueInner (realHead v p) (realHead v p') := by
    rw [residueInner_euclidean, residueInner_euclidean, hT, hT, LinearIsometryEquiv.inner_map_map]
  simp only [markedMixedGram_eq, eq]

end Definition

section WittInvariance

variable {R P I G Places : Type*} {D : Places → Type*} {n m : ℕ}
  [CommRing R] [StarRing R] [Group G] [MeasurableSpace G] [MeasurableMul G]
  [Fintype P] [Fintype I] [Fintype Places] [DecidableEq Places] [∀ v, Fintype (D v)]

/-- Evaluate the additive character on the marked root sum at `−σ/(Mδ_E)`. -/
def markedRootPhase (additive : R → ℂ) (den : Rˣ) (r : R) : ℂ :=
  additive (-(↑den⁻¹ : R) * r)

/-- This is equation (24)'s mixed Gram integrand, invariant under both translations by
`H ∩ J`. Its level invariance is a conclusion derived from the root-coordinate formula,
normalization of the unipotent group, and a Haar change of variables. -/
theorem markedMixedGram_witt_level (realHead : ∀ v, P → D v → ℂ)
    (ρ : G →* WittMatrix R (n+1) m) (hρ : Function.Injective ρ) (U H J : Subgroup G)
    (hU : ∀ u, u ∈ U ↔ ∃ b : WittUpper R (n+1) m,
      ρ u = b.matrix ∧ LiuOrbitalStep.LowerUnitriangular b.E ∧ LiuOrbitalStep.UpperUnitriangular b.A)
    (z : Fin m → R)
    (hH : ∀ k ∈ H, ∃ L : Matrix (Fin m) (Fin m) R, ρ k = middleOnly L ∧ L *ᵥ z = z)
    (ψ : U →* ℂ) (additive : R → ℂ) (den : Rˣ)
    (hψ : ∀ u : U, ψ u = markedRootPhase additive den (simpleRootSum z (ρ u)))
    (htriv : ∀ u : U, (u : G) ∈ J → ψ u = 1) (rep : I → G)
    (μ : Measure G) [IsMulLeftInvariant μ] (density : P → ℝ) (w : P → G)
    (Λ Q : P → Square R (n+1)) (hw : ∀ p, ρ (w p) = headMiddle (Λ p) (Q p) 1)
    (k : G) (hk : k ∈ H ⊓ J) (l : G) :
    markedMixedGram realHead μ U J ψ rep density w (k*l) =
      markedMixedGram realHead μ U J ψ rep density w l ∧
    markedMixedGram realHead μ U J ψ rep density w (l*k) =
      markedMixedGram realHead μ U J ψ rep density w l := by
  have h (p : P) (g : G) := besselTopTensor_witt_level ρ hρ U H J hU z hH ψ
    (markedRootPhase additive den) hψ htriv rep μ (density p) (w p) (Λ p) (Q p) (hw p) k hk g
  exact ⟨mixedGramIntegrand_left_level _ _ l k (fun p g => (h p g).1),
    mixedGramIntegrand_right_level _ _ l k (fun p g => (h p g).2)⟩

#print axioms markedMixedGram_eq
#print axioms markedMixedGram_nonneg
#print axioms markedMixedGram_common_real_unitary
#print axioms markedMixedGram_witt_level

end WittInvariance

section CompactStep

variable {R P I G Places : Type*} {D : Places → Type*} {n m : ℕ}
  [CommRing R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  [Fintype P] [Fintype I] [Fintype Places] [DecidableEq Places] [∀ v, Fintype (D v)]

set_option maxHeartbeats 1000000 in
/-- The common-entry sum is a compact step test on the last-floor subgroup. Joint support is
supplied by the Witt block recovery for each head, using the actual extension of the character. -/
theorem markedMixedGram_lastFloor_step (realHead : ∀ v, P → D v → ℂ)
    (ρ : G →* WittMatrix R (n+1) m) (hρ : IsClosedEmbedding ρ) (U J K Lgroup : Subgroup G)
    (hJK : J ≤ K) (hK : IsCompact (K : Set G)) (hJopen : IsOpen (J : Set G))
    (hLclosed : IsClosed (Lgroup : Set G))
    (hU : ∀ u ∈ U, ∃ b : WittUpper R (n+1) m,
      ρ u = b.matrix ∧ LowerUnitriangular b.E ∧ UpperUnitriangular b.A)
    (hL : ∀ l ∈ Lgroup, ∃ d : Matrix (Fin m) (Fin m) R, ρ l = middleOnly d)
    (J₀ Jinv : Matrix (Fin m) (Fin m) R) (hJ₀ : Jinv * J₀ = 1)
    (hgram : ∀ g, (ρ g)ᴴ * wittGram J₀ * ρ g = wittGram J₀)
    (ψ : U →* ℂ) (htriv : ∀ u : U, (u : G) ∈ J → ψ u = 1)
    (rep : I → G) (hrep : ∀ c, rep c ∈ K) (hnorm : ∀ c j, j ∈ J → rep c * j * (rep c)⁻¹ ∈ J)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (density : P → ℝ) (w : P → G)
    (heads : P → Fin (n+1) → Rˣ) (Q : P → Square R (n+1))
    (hw : ∀ p, ρ (w p) = headMiddle (headDiagonal (heads p)) (Q p) 1) :
    IsLocallyConstant (fun l : Lgroup => markedMixedGram realHead μ U J ψ rep density w l) ∧
      HasCompactSupport (fun l : Lgroup => markedMixedGram realHead μ U J ψ rep density w l) := by
  let V (p : P) (l : Lgroup) := besselTopTensor μ U J ψ rep (density p) (w p) l
  have hV (p : P) : IsLocallyConstant (V p) ∧ HasCompactSupport (V p) := by
    obtain ⟨hc, hs, _⟩ := besselTensor_step_from_witt_model μ U J K Lgroup hJK hK hJopen hLclosed
      (besselCharacter U J ψ) (besselCharacter_support U J ψ) (besselCharacter_rightJ U J ψ htriv)
      rep hrep hnorm ρ hρ J₀ Jinv hJ₀ hgram (heads p) (Q p) (w p) (hw p) hU hL
      residueTensor residueTensor_zero_left residueTensor_zero_right (density p)
    exact ⟨hc, hs⟩
  exact mixedGramIntegrand_step (archProductVector realHead) V (fun p => (hV p).1) (fun p => (hV p).2)

#print axioms markedMixedGram_lastFloor_step

end CompactStep

end LiuOrbitalSupport
