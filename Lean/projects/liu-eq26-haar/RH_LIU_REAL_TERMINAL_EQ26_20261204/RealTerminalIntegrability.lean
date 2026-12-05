import RealTerminalFromEntry
import RealTerminalSupport

/-! The actual graph-cut tensor has a compactly supported Haar integrand. -/

open Set Topology Function MeasureTheory LiuOrbitalStep LiuOrbitalSupport
open scoped TensorProduct ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace LiuRealTerminal

variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem continuous_conjugateValue : Continuous (conjugateValue (I := I)) :=
  (PiLp.continuous_toLp 2 (fun _ : I => ℂ)).comp <|
    continuous_pi fun i => Complex.continuous_conj.comp (PiLp.continuous_apply 2 (fun _ : I => ℂ) i)

theorem continuous_hermitianOuter : Continuous (uncurry (hermitianOuter (I := I))) :=
  (TensorProduct.continuous_tmul (𝕜 := ℂ) (E := RealValue I) (F := RealValue I)).comp <|
    continuous_fst.prodMk (continuous_conjugateValue.comp continuous_snd)

omit [Fintype I] in
@[simp] theorem hermitianOuter_zero_left (y : RealValue I) : hermitianOuter 0 y = 0 := by
  simp [hermitianOuter]

omit [Fintype I] in
@[simp] theorem hermitianOuter_zero_right (x : RealValue I) : hermitianOuter x 0 = 0 := by
  have hz : conjugateValue (0 : RealValue I) = 0 := by ext i; simp
  simp [hermitianOuter, hz]

variable {S G Q : Type*} [Group S] [Group G] [MeasurableSpace S] [MeasurableSpace Q]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {n m : ℕ}

/-- A nonzero actual cut value moves into the original norm box. The two-cut argument then
gives Haar integrability of the tensor for each head. -/
theorem RealCutDatum.head_integrable
    (B : RealCutDatum (S := S) (G := G) (Q := Q) (I := I)) (hF : Continuous B.value)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ρ : G →* WittMatrix ℂ n m) (hρ : IsClosedEmbedding ρ)
    (J Jinv : Matrix (Fin m) (Fin m) ℂ) (hJ : Jinv * J = 1)
    (hgram : ∀ g, (ρ g)ᴴ * wittGram J * ρ g = wittGram J)
    (U H L : Subgroup G) (hR : 0 < B.radius)
    (hfactor : ∀ s : S, ∃ h ∈ H, ∃ u ∈ U, B.graph s = h*u)
    (hsize : ∀ h ∈ H, ∀ y, B.size (h*y) = B.size y)
    (toWitt : WittMatrix ℂ n m → WittMatrix ℂ n m) (hWitt : Continuous toWitt)
    (hbox : ∀ g, B.size g < B.radius → ρ g ∈ toWitt '' {M | ‖M‖ ≤ B.radius})
    (hU : ∀ u ∈ U, ∃ b : WittUpper ℂ n m,
      ρ u = b.matrix ∧ LowerUnitriangular b.E ∧ UpperUnitriangular b.A)
    (hL : ∀ l ∈ L, ∃ d : Matrix (Fin m) (Fin m) ℂ, ρ l = middleOnly d)
    (p : Fin n → ℂˣ) (Qhead : Square ℂ n) (w σ : G) (hσ : σ ∈ L)
    (hw : ρ w = headMiddle (headDiagonal p) Qhead 1) :
    Integrable (fun y => hermitianOuter (B.value y) (B.value ((w*σ)⁻¹*y))) μ := by
  refine real_terminal_integrable μ ρ hρ J Jinv hJ hgram U L _
    (isCompact_witt_box B.radius toWitt hWitt) B.value hF ?_ hU hL p Qhead w σ hσ hw
    hermitianOuter continuous_hermitianOuter hermitianOuter_zero_left hermitianOuter_zero_right
  intro y hy
  obtain ⟨u, hu, hlt⟩ := realCutBessel_nonzero_move B.graphMeasure B.graph B.action B.coefficient
    B.basePoint B.vector B.quotientMeasure B.quotientRepresentative B.dimension B.size B.radius
    hR U H hfactor hsize y hy
  exact ⟨u, hu, hbox (u*y) hlt⟩

#print axioms RealCutDatum.head_integrable

end LiuRealTerminal
