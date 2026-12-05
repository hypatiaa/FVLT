import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-! The graph integral and scalar cutoff from Liu §12.4 that feed the terminal tensors of §11.3. -/

open Set MeasureTheory MeasureTheory.Measure

namespace LiuRealTerminal

variable {S G E Q : Type*} [Group S] [Group G] [MeasurableSpace S] [MeasurableSpace Q]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The marked graph average `A(y)` of §12.4, with the given discrete-series coefficient
and the unitary value representation of `S = UH`. -/
noncomputable def graphBessel (ν : Measure S) (ι : S →* G) (action : S →* (E ≃ₗᵢ[ℂ] E))
    (coefficient : G → ℂ) (x₀ : G) (v₀ : E) (y : G) : E :=
  ∫ s, coefficient (x₀⁻¹ * ι s * y) • (action s).symm v₀ ∂ν

theorem graphBessel_left [MeasurableMul S] [CompleteSpace E] (ν : Measure S) [IsMulRightInvariant ν]
    (ι : S →* G) (action : S →* (E ≃ₗᵢ[ℂ] E)) (coefficient : G → ℂ) (x₀ : G) (v₀ : E)
    (t : S) (y : G) : graphBessel ν ι action coefficient x₀ v₀ (ι t * y) =
      action t (graphBessel ν ι action coefficient x₀ v₀ y) := by
  let f (s : S) := coefficient (x₀⁻¹ * ι s * y) • (action s).symm v₀
  have harg (s : S) : x₀⁻¹ * ι s * (ι t * y) = x₀⁻¹ * ι (s*t) * y := by
    rw [map_mul]; group
  have hact (s : S) : action t ((action (s*t)).symm v₀) = (action s).symm v₀ := by
    rw [map_mul]
    change action t ((action t).symm ((action s).symm v₀)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  calc
    graphBessel ν ι action coefficient x₀ v₀ (ι t * y) =
        ∫ s, action t (f (s*t)) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by
        simp only [f, map_smul, harg, hact]
    _ = ∫ s, action t (f s) ∂ν := integral_mul_right_eq_self (fun s => action t (f s)) t
    _ = action t (graphBessel ν ι action coefficient x₀ v₀ y) :=
      (action t).toLinearIsometry.integral_comp_comm f

/-- The left graph length of §12.4. Only the specified Euclidean size of the original
matrix realization enters. -/
noncomputable def graphLength (ι : S →* G) (size : G → ℝ) (y : G) : ℝ :=
  sInf (range fun s : S => size (ι s * y) + 1)

omit [MeasurableSpace S] in
theorem graphLength_left (ι : S →* G) (size : G → ℝ) (t : S) (y : G) :
    graphLength ι size (ι t*y) = graphLength ι size y := by
  unfold graphLength
  congr 1
  ext a
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s*t, by simpa only [map_mul, mul_assoc] using hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨s*t⁻¹, ?_⟩
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using hs

/-- The actual scalar cutoff. -/
noncomputable def graphCutoff (ι : S →* G) (size : G → ℝ) (Rb : ℝ) (y : G) : ℝ :=
  max 0 (min 1 (2 - 2 * graphLength ι size y / Rb))

omit [MeasurableSpace S] in
theorem graphCutoff_left (ι : S →* G) (size : G → ℝ) (Rb : ℝ) (t : S) (y : G) :
    graphCutoff ι size Rb (ι t*y) = graphCutoff ι size Rb y := by
  simp only [graphCutoff, graphLength_left]

omit [MeasurableSpace S] in
theorem graphCutoff_nonzero_witness (ι : S →* G) (size : G → ℝ) (Rb : ℝ) (hRb : 0 < Rb)
    (y : G) (hn : graphCutoff ι size Rb y ≠ 0) : ∃ s : S, size (ι s*y) < Rb := by
  have hlt : graphLength ι size y < Rb := by
    by_contra! h
    have h₂ : 2 ≤ 2 * graphLength ι size y / Rb := by
      apply (le_div_iff₀ hRb).mpr
      linarith
    exact hn (max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr h₂)))
  obtain ⟨a, ⟨s, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (range_nonempty (fun s : S => size (ι s*y) + 1)) hlt
  exact ⟨s, by linarith⟩

/-- The normalization `√d_I / ‖A‖₂` on the Bessel quotient. `representative` picks a
representative of each quotient point for this scalar integral. -/
noncomputable def graphNormalization (ξ : Measure Q) (representative : Q → G)
    (dI : ℕ) (A : G → E) : ℝ := Real.sqrt (dI : ℝ) /
  Real.sqrt (∫ q, ‖A (representative q)‖ ^ 2 ∂ξ)

/-- The specific cut vector `F = χ W`, where `W = (√d_I / ‖A‖₂) A`. -/
noncomputable def realCutBessel (ν : Measure S) (ι : S →* G) (action : S →* (E ≃ₗᵢ[ℂ] E))
    (coefficient : G → ℂ) (x₀ : G) (v₀ : E) (ξ : Measure Q) (representative : Q → G)
    (dI : ℕ) (size : G → ℝ) (Rb : ℝ) (y : G) : E :=
  let A := graphBessel ν ι action coefficient x₀ v₀
  ((graphCutoff ι size Rb y * graphNormalization ξ representative dI A : ℝ) : ℂ) • A y

/-- The graph average and the left-invariant scalar cutoff give the exact equivariance of `F`.
In particular this derives the compact `H`-action on `F` used in §11.3. -/
theorem realCutBessel_left [MeasurableMul S] [CompleteSpace E] (ν : Measure S) [IsMulRightInvariant ν]
    (ι : S →* G) (action : S →* (E ≃ₗᵢ[ℂ] E)) (coefficient : G → ℂ) (x₀ : G) (v₀ : E)
    (ξ : Measure Q) (representative : Q → G) (dI : ℕ) (size : G → ℝ) (Rb : ℝ) (t : S) (y : G) :
    realCutBessel ν ι action coefficient x₀ v₀ ξ representative dI size Rb (ι t*y) =
      action t (realCutBessel ν ι action coefficient x₀ v₀ ξ representative dI size Rb y) := by
  simp only [realCutBessel, graphCutoff_left, graphBessel_left, map_smul]

/-- The exact cutoff supplies the support used in the terminal tensor estimate. Removing the
compact factor from the original graph move uses the Euclidean isometry of that factor. -/
theorem realCutBessel_nonzero_move (ν : Measure S) (ι : S →* G) (action : S →* (E ≃ₗᵢ[ℂ] E))
    (coefficient : G → ℂ) (x₀ : G) (v₀ : E) (ξ : Measure Q) (representative : Q → G)
    (dI : ℕ) (size : G → ℝ) (Rb : ℝ) (hRb : 0 < Rb) (U H : Subgroup G)
    (hfactor : ∀ s : S, ∃ h ∈ H, ∃ u ∈ U, ι s = h*u)
    (hsize : ∀ h ∈ H, ∀ y, size (h*y) = size y) (y : G)
    (hF : realCutBessel ν ι action coefficient x₀ v₀ ξ representative dI size Rb y ≠ 0) :
    ∃ u ∈ U, size (u*y) < Rb := by
  have hn : graphCutoff ι size Rb y ≠ 0 := by
    intro hz
    exact hF (by simp [realCutBessel, hz])
  obtain ⟨s, hlt⟩ := graphCutoff_nonzero_witness ι size Rb hRb y hn
  obtain ⟨h, hh, u, hu, heq⟩ := hfactor s
  rw [heq, mul_assoc, hsize h hh] at hlt
  exact ⟨u, hu, hlt⟩

#print axioms graphBessel_left
#print axioms realCutBessel_left
#print axioms realCutBessel_nonzero_move

end LiuRealTerminal
