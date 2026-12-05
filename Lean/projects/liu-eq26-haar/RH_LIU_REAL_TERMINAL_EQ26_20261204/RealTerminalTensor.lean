import RealCutBessel
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! Liu §11.3: the Haar orbital tensor, the actual scale, and the common two-factor unitary. -/

open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ComplexConjugate

namespace LiuRealTerminal

abbrev RealValue (I : Type*) := EuclideanSpace ℂ I
abbrev RealTensor (I : Type*) := RealValue I ⊗[ℂ] RealValue I

section Values

variable {I : Type*}

/-- The complex conjugate coordinates identify the Hermitian dual with a second copy of the
coordinate space. -/
noncomputable def conjugateValue (x : RealValue I) : RealValue I :=
  WithLp.toLp 2 (fun i => conj (x i))

@[simp] theorem conjugateValue_apply (x : RealValue I) (i : I) : conjugateValue x i = conj (x i) := rfl

@[simp] theorem conjugateValue_involutive (x : RealValue I) : conjugateValue (conjugateValue x) = x := by
  ext i
  simp

@[simp] theorem conjugateValue_add (x y : RealValue I) :
    conjugateValue (x+y) = conjugateValue x + conjugateValue y := by
  ext i
  simp

@[simp] theorem conjugateValue_smul (c : ℂ) (x : RealValue I) :
    conjugateValue (c • x) = conj c • conjugateValue x := by
  ext i
  simp [map_mul]

variable [Fintype I]

@[simp] theorem norm_conjugateValue (x : RealValue I) : ‖conjugateValue x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp

/-- The action on the Hermitian dual has conjugated matrix entries and is itself unitary. -/
noncomputable def conjugateUnitary (U : RealValue I ≃ₗᵢ[ℂ] RealValue I) : RealValue I ≃ₗᵢ[ℂ] RealValue I where
  toLinearEquiv :=
    { toFun := fun x => conjugateValue (U (conjugateValue x))
      invFun := fun x => conjugateValue (U.symm (conjugateValue x))
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  norm_map' := by intro x; simp

/-- Realization of `x ⊗ y*` in the Hilbert tensor product. -/
noncomputable def hermitianOuter (x y : RealValue I) : RealTensor I := x ⊗ₜ[ℂ] conjugateValue y

/-- The single unitary attached to the compact pair. Its construction contains no head. -/
noncomputable def terminalTransport (U V : RealValue I ≃ₗᵢ[ℂ] RealValue I) : RealTensor I ≃ₗᵢ[ℂ] RealTensor I :=
  TensorProduct.congrIsometry U (conjugateUnitary V)

theorem terminalTransport_outer (U V : RealValue I ≃ₗᵢ[ℂ] RealValue I) (x y : RealValue I) :
    terminalTransport U V (hermitianOuter x y) = hermitianOuter (U x) (V y) := by
  simp only [terminalTransport, hermitianOuter, TensorProduct.congrIsometry_apply,
    TensorProduct.congr_tmul]
  change U x ⊗ₜ[ℂ] conjugateValue (V (conjugateValue (conjugateValue y))) = _
  rw [conjugateValue_involutive]

/-- Orthonormal tensor coordinates used by the earlier mixed Gram integrand. -/
noncomputable def terminalCoordinates : RealTensor I ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I × I) :=
  ((EuclideanSpace.basisFun I ℂ).tensorProduct (EuclideanSpace.basisFun I ℂ)).repr

theorem terminalCoordinates_outer (x y : RealValue I) (i j : I) :
    terminalCoordinates (hermitianOuter x y) (i,j) = x i * conj (y j) := by
  simp [terminalCoordinates, hermitianOuter, mul_comm]

end Values

section Orbit

variable {G H I : Type*} [Group G] [Group H] [Fintype I]
  [MeasurableSpace G] [MeasurableMul G]

/-- `T_p(σ)` uses the full original Haar measure, the marked cut function and the inverse
argument `(wₚσ)⁻¹ y` from §11.3. -/
noncomputable def terminalTensor (μ : Measure G) (F : G → RealValue I) (w σ : G) : RealTensor I :=
  ∫ y, hermitianOuter (F y) (F ((w*σ)⁻¹*y)) ∂μ

theorem terminalTensor_transport (μ : Measure G) [IsMulLeftInvariant μ]
    (ι : H →* G) (action : H →* (RealValue I ≃ₗᵢ[ℂ] RealValue I))
    (F : G → RealValue I) (hF : ∀ h y, F (ι h*y) = action h (F y))
    (w a σ : G) (h₁ h₂ : H) (hd : σ = ι h₁*a*ι h₂) (hw : Commute w (ι h₁)) :
    terminalTensor μ F w σ =
      terminalTransport (action h₁) (action h₂⁻¹) (terminalTensor μ F w a) := by
  let transport := terminalTransport (action h₁) (action h₂⁻¹)
  have hwσ : w*σ = ι h₁*(w*a)*ι h₂ := by
    rw [hd, ← mul_assoc, ← mul_assoc, hw.eq, mul_assoc (ι h₁) w a]
  have harg (y : G) : (w*σ)⁻¹*(ι h₁*y) = ι h₂⁻¹*((w*a)⁻¹*y) := by
    rw [hwσ, map_inv]
    group
  calc
    terminalTensor μ F w σ = ∫ y, hermitianOuter (F (ι h₁*y)) (F ((w*σ)⁻¹*(ι h₁*y))) ∂μ :=
      (integral_mul_left_eq_self (fun y => hermitianOuter (F y) (F ((w*σ)⁻¹*y))) (ι h₁)).symm
    _ = ∫ y, transport (hermitianOuter (F y) (F ((w*a)⁻¹*y))) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change hermitianOuter (F (ι h₁*y)) (F ((w*σ)⁻¹*(ι h₁*y))) =
          transport (hermitianOuter (F y) (F ((w*a)⁻¹*y)))
        rw [harg, hF, hF, terminalTransport_outer]
    _ = transport (terminalTensor μ F w a) :=
      transport.toContinuousLinearEquiv.integral_comp_comm _

end Orbit

section Scaling

variable {G P I : Type*} {r : ℕ} [Group G] [Fintype I] [MeasurableSpace G] [MeasurableMul G]

/-- The printed `Aₚ` at §11.3, with `√c_G` divided by `d_I`, the positive part of
`|c|²-1`, and the proper-head powers in the original order. -/
noncomputable def terminalScale (cG : ℝ) (dI k : ℕ) (c : ℂ) (p : Fin r → ℂ) : ℝ :=
  Real.sqrt cG / (dI : ℝ) * (max 0 (‖c‖^2 - 1)) ^ (((k : ℝ) - 1)/2) *
    ∏ i, ‖p i‖ ^ (k+1+2*(r-i.val-1))

theorem terminalScale_zero_on_boundary (cG : ℝ) (dI k : ℕ) (c : ℂ) (p : Fin r → ℂ)
    (hk : 1 < k) (hc : ‖c‖ = 1) : terminalScale cG dI k c p = 0 := by
  have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have he : ((k : ℝ)-1)/2 ≠ 0 := ne_of_gt (by positivity)
  simp [terminalScale, hc, Real.zero_rpow he]

/-- The actual scaled terminal vector at the requested representative. -/
noncomputable def scaledTerminal (μ : Measure G) (F : G → RealValue I) (cG : ℝ) (dI k : ℕ)
    (c : ℂ) (p : Fin r → ℂ) (w σ : G) : RealTensor I :=
  ((terminalScale cG dI k c p : ℝ) : ℂ) • terminalTensor μ F w σ

variable {H : Type*} [Group H]

/-- At a common last entry, the same unitary transports *every* scaled head. The compact
factors are chosen for the common representative, once for the entire family. -/
theorem scaledTerminal_common_transport (μ : Measure G) [IsMulLeftInvariant μ]
    (ι : H →* G) (action : H →* (RealValue I ≃ₗᵢ[ℂ] RealValue I))
    (F : G → RealValue I) (hF : ∀ h y, F (ι h*y) = action h (F y))
    (cG : ℝ) (dI k : ℕ) (c : ℂ) (heads : P → Fin r → ℂ) (w : P → G)
    (a σ : G) (h₁ h₂ : H) (hd : σ = ι h₁*a*ι h₂) (hw : ∀ p, Commute (w p) (ι h₁)) :
    ∃ T : RealTensor I ≃ₗᵢ[ℂ] RealTensor I, ∀ p,
      scaledTerminal μ F cG dI k c (heads p) (w p) σ =
        T (scaledTerminal μ F cG dI k c (heads p) (w p) a) := by
  refine ⟨terminalTransport (action h₁) (action h₂⁻¹), ?_⟩
  intro p
  rw [scaledTerminal, scaledTerminal, terminalTensor_transport μ ι action F hF (w p) a σ h₁ h₂ hd (hw p),
    map_smul]

/-- In orthonormal coordinates, the same transport acts on every head vector supplied to
the real-place Gram product. -/
theorem scaledTerminal_common_coordinate_transport (μ : Measure G) [IsMulLeftInvariant μ]
    (ι : H →* G) (action : H →* (RealValue I ≃ₗᵢ[ℂ] RealValue I))
    (F : G → RealValue I) (hF : ∀ h y, F (ι h*y) = action h (F y))
    (cG : ℝ) (dI k : ℕ) (c : ℂ) (heads : P → Fin r → ℂ) (w : P → G)
    (a σ : G) (h₁ h₂ : H) (hd : σ = ι h₁*a*ι h₂) (hw : ∀ p, Commute (w p) (ι h₁)) :
    ∃ T : EuclideanSpace ℂ (I × I) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I × I), ∀ p,
      terminalCoordinates (scaledTerminal μ F cG dI k c (heads p) (w p) σ) =
        T (terminalCoordinates (scaledTerminal μ F cG dI k c (heads p) (w p) a)) := by
  obtain ⟨T, hT⟩ := scaledTerminal_common_transport μ ι action F hF cG dI k c heads w a σ h₁ h₂ hd hw
  refine ⟨((terminalCoordinates (I := I)).symm.trans T).trans (terminalCoordinates (I := I)), ?_⟩
  intro p
  simp only [hT p, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]

#print axioms terminalTensor_transport
#print axioms terminalScale_zero_on_boundary
#print axioms scaledTerminal_common_transport
#print axioms scaledTerminal_common_coordinate_transport

end Scaling

end LiuRealTerminal
