import RealTerminalTensor
import RealTerminalRepresentative
import BesselTensorLevel

/-! The graph cut and the actual terminal entry together determine the mixed Gram data. -/

open MeasureTheory MeasureTheory.Measure
open LiuOrbitalSection LiuOrbitalStep LiuOrbitalSupport

namespace LiuRealTerminal

variable {S G Q I : Type*} [Group S] [Group G] [MeasurableSpace S] [MeasurableSpace Q]

/-- The original inputs for the real Bessel graph integral and its cut. -/
structure RealCutDatum [Fintype I] where
  graphMeasure : Measure S
  graph : S →* G
  action : S →* (RealValue I ≃ₗᵢ[ℂ] RealValue I)
  coefficient : G → ℂ
  basePoint : G
  vector : RealValue I
  quotientMeasure : Measure Q
  quotientRepresentative : Q → G
  dimension : ℕ
  size : G → ℝ
  radius : ℝ

namespace RealCutDatum

variable [Fintype I] (B : RealCutDatum (S := S) (G := G) (Q := Q) (I := I))

noncomputable def value : G → RealValue I :=
  realCutBessel B.graphMeasure B.graph B.action B.coefficient B.basePoint B.vector
    B.quotientMeasure B.quotientRepresentative B.dimension B.size B.radius

theorem value_equivariant [MeasurableMul S] [IsMulRightInvariant B.graphMeasure] (s : S) (y : G) :
    B.value (B.graph s * y) = B.action s (B.value y) :=
  realCutBessel_left B.graphMeasure B.graph B.action B.coefficient B.basePoint B.vector
    B.quotientMeasure B.quotientRepresentative B.dimension B.size B.radius s y

variable [MeasurableSpace G] [MeasurableMul G] {r : ℕ}

/-- A coordinate vector for the weighted orbital integral used in the mixed Gram product. -/
noncomputable def headCoordinates (μ : Measure G) (cG : ℝ) (k : ℕ) (c : ℂ)
    (p : Fin r → ℂ) (w σ : G) : EuclideanSpace ℂ (I × I) :=
  terminalCoordinates (scaledTerminal μ B.value cG B.dimension k c p w σ)

omit [MeasurableMul G] in
theorem headCoordinates_boundary (μ : Measure G) (cG : ℝ) (k : ℕ) (c : ℂ)
    (p : Fin r → ℂ) (w σ : G) (hk : 1 < k) (hc : ‖c‖ = 1) :
    B.headCoordinates μ cG k c p w σ = 0 := by
  simp [headCoordinates, scaledTerminal, terminalScale_zero_on_boundary _ _ _ _ _ hk hc]

variable {V P : Type*} [AddCommGroup V] [Module ℂ V]
  {h : HermitianForm ℂ V} {n m : ℕ}

/-- Choose the compact factors from the *actual* last entry. The graph equivariance and
head-block commutation are derived, and the compact factors are common to the heads. -/
theorem graphTerminal_from_last_entry [MeasurableMul S] [IsMulRightInvariant B.graphMeasure]
    (μ : Measure G) [IsMulLeftInvariant μ] (cG : ℝ) (k : ℕ)
    (f : TerminalFrame h) (hs : h.IsSymm) (hp : f.PositiveComplement)
    (floor : unitaryGroup h →* G) (graphH : f.stabilizer →* S)
    (hgraphH : ∀ g, B.graph (graphH g) = floor (f.stabilizer.subtype g))
    (ρ : G →* WittMatrix ℂ (n+1) m) (hρ : Function.Injective ρ)
    (hmid : ∀ g : f.stabilizer, ∃ L, ρ (floor (f.stabilizer.subtype g)) = middleOnly L)
    (heads : P → Fin r → ℂ) (w : P → G) (headLeft headRight : P → Square ℂ (n+1))
    (hw : ∀ p, ρ (w p) = headMiddle (headLeft p) (headRight p) 1)
    (σ : unitaryGroup h) :
    ∃ T : EuclideanSpace ℂ (I × I) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I × I), ∀ p,
      B.headCoordinates μ cG k (f.terminalEntry σ) (heads p) (w p) (floor σ) =
        T (B.headCoordinates μ cG k (f.terminalEntry σ) (heads p) (w p)
          (floor (f.representativeUnitary hs (f.terminalEntry σ)
            (f.terminalEntry_admissible hs hp σ)))) := by
  obtain ⟨g₁, g₂, hσ⟩ := f.unitary_double_coset hs hp σ
  let ιH := floor.comp f.stabilizer.subtype
  have hF (g : f.stabilizer) (y : G) : B.value (ιH g * y) = (B.action.comp graphH) g (B.value y) := by
    simpa only [ιH, MonoidHom.comp_apply, hgraphH g] using B.value_equivariant (graphH g) y
  have hd : floor σ = ιH g₁ * floor (f.representativeUnitary hs (f.terminalEntry σ)
      (f.terminalEntry_admissible hs hp σ)) * ιH g₂ := by
    simpa only [map_mul, ιH, MonoidHom.comp_apply] using congrArg floor hσ
  have hcomm (p : P) : Commute (w p) (ιH g₁) := by
    obtain ⟨L, hL⟩ := hmid g₁
    exact witt_head_commutes_level ρ hρ (w p) (ιH g₁)
      (headLeft p) (headRight p) L (hw p) hL
  exact scaledTerminal_common_coordinate_transport μ ιH (B.action.comp graphH) B.value hF
    cG B.dimension k (f.terminalEntry σ) heads w _ _ g₁ g₂ hd hcomm

/-- Two choices of terminal element with equal last entry give unitary-equivalent entire
families, in the same coordinates used by the mixed Gram product. -/
theorem graphTerminal_common_entry [MeasurableMul S] [IsMulRightInvariant B.graphMeasure]
    (μ : Measure G) [IsMulLeftInvariant μ] (cG : ℝ) (k : ℕ)
    (f : TerminalFrame h) (hs : h.IsSymm) (hp : f.PositiveComplement)
    (floor : unitaryGroup h →* G) (graphH : f.stabilizer →* S)
    (hgraphH : ∀ g, B.graph (graphH g) = floor (f.stabilizer.subtype g))
    (ρ : G →* WittMatrix ℂ (n+1) m) (hρ : Function.Injective ρ)
    (hmid : ∀ g : f.stabilizer, ∃ L, ρ (floor (f.stabilizer.subtype g)) = middleOnly L)
    (heads : P → Fin r → ℂ) (w : P → G) (headLeft headRight : P → Square ℂ (n+1))
    (hw : ∀ p, ρ (w p) = headMiddle (headLeft p) (headRight p) 1)
    (σ τ : unitaryGroup h) (he : f.terminalEntry σ = f.terminalEntry τ) :
    ∃ T : EuclideanSpace ℂ (I × I) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I × I), ∀ p,
      B.headCoordinates μ cG k (f.terminalEntry τ) (heads p) (w p) (floor τ) =
        T (B.headCoordinates μ cG k (f.terminalEntry σ) (heads p) (w p) (floor σ)) := by
  obtain ⟨U, hU⟩ := B.graphTerminal_from_last_entry μ cG k f hs hp floor graphH hgraphH ρ hρ
    hmid heads w headLeft headRight hw σ
  obtain ⟨W, hW⟩ := B.graphTerminal_from_last_entry μ cG k f hs hp floor graphH hgraphH ρ hρ
    hmid heads w headLeft headRight hw τ
  let C := {z : ℂ // 1 ≤ ‖z‖}
  let cσ : C := ⟨f.terminalEntry σ, f.terminalEntry_admissible hs hp σ⟩
  let cτ : C := ⟨f.terminalEntry τ, f.terminalEntry_admissible hs hp τ⟩
  have hc : cσ = cτ := Subtype.ext he
  let A (c : C) (p : P) := B.headCoordinates μ cG k c.1 (heads p) (w p)
    (floor (f.representativeUnitary hs c.1 c.2))
  refine ⟨U.symm.trans W, fun p => ?_⟩
  change B.headCoordinates μ cG k (f.terminalEntry τ) (heads p) (w p) (floor τ) =
    W (U.symm (B.headCoordinates μ cG k (f.terminalEntry σ) (heads p) (w p) (floor σ)))
  have hσ : B.headCoordinates μ cG k (f.terminalEntry σ) (heads p) (w p) (floor σ) =
      U (A cσ p) := hU p
  have hτ : B.headCoordinates μ cG k (f.terminalEntry τ) (heads p) (w p) (floor τ) =
      W (A cτ p) := hW p
  calc
    _ = W (A cτ p) := hτ
    _ = W (A cσ p) := congrArg (fun c : C => W (A c p)) hc.symm
    _ = W (U.symm (U (A cσ p))) := by rw [LinearIsometryEquiv.symm_apply_apply]
    _ = _ := congrArg (fun v : EuclideanSpace ℂ (I × I) => W (U.symm v)) hσ.symm

#print axioms graphTerminal_from_last_entry
#print axioms graphTerminal_common_entry

end RealCutDatum
end LiuRealTerminal
