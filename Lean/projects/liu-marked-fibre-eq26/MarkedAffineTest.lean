import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The finite test in Liu §13.3

`ι` is the closed inclusion of the marked source vector space into the ambient
space in §10.4. `basisInv` is the coordinate homeomorphism for `Bπ_T⁻¹` and
`c` is `t / N`. The second factor records the coordinates off `T`.

The theorem takes the ambient test `Ψ_t` of §13.2 as data. The proofs concern
pullback, the off-`T` lattice indicator, and source-level invariance.
-/

open Set Topology

namespace LiuMarkedAffineTest

section Coordinate

variable {R X V W : Type*} [Semiring R] [AddCommGroup V] [Module R V]
  [TopologicalSpace V] [TopologicalSpace W]

/-- The coordinate `Bπ_T⁻¹(y_T − (t/N)z)` used in Liu §13.3. -/
def affineCoordinate (ι : X → V) (basisInv : V ≃ₜ W) (c : R) (z : V) (y : X) : W :=
  basisInv (ι y - c • z)

theorem affineCoordinate_equivariant (ι : X → V) (basisInv : V ≃ₜ W) (c : R) (z : V)
    (g : X → X) (a : V →ₗ[R] V) (hι : ∀ y, ι (g y) = a (ι y)) (hz : a z = z)
    (y : X) :
    affineCoordinate ι basisInv c z (g y) =
      basisInv (a (basisInv.symm (affineCoordinate ι basisInv c z y))) := by
  simp only [affineCoordinate, basisInv.symm_apply_apply, hι, map_sub, map_smul, hz]

variable [TopologicalSpace X] [IsTopologicalAddGroup V]

theorem affineCoordinate_isClosedEmbedding (ι : X → V) (hι : IsClosedEmbedding ι)
    (basisInv : V ≃ₜ W) (c : R) (z : V) :
    IsClosedEmbedding (affineCoordinate ι basisInv c z) :=
  basisInv.isClosedEmbedding.comp ((Homeomorph.subRight (c • z)).isClosedEmbedding.comp hι)

end Coordinate

section FiniteTest

variable {X O W : Type*}

/-- Liu's finite test, extended by zero away from the integral lattice off `T`. -/
noncomputable def finiteTest (e : X → W) (L : Set O) (ψ : W → ℝ) : X × O → ℝ :=
  (Prod.snd ⁻¹' L).indicator (fun y => ψ (e y.1))

theorem finiteTest_of_integral (e : X → W) (L : Set O) (ψ : W → ℝ)
    (y : X × O) (hy : y.2 ∈ L) : finiteTest e L ψ y = ψ (e y.1) :=
  Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' L from hy) _

theorem finiteTest_of_not_integral (e : X → W) (L : Set O) (ψ : W → ℝ)
    (y : X × O) (hy : y.2 ∉ L) : finiteTest e L ψ y = 0 :=
  Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' L from hy) _

theorem support_finiteTest (e : X → W) (L : Set O) (ψ : W → ℝ) :
    Function.support (finiteTest e L ψ) = (e ⁻¹' Function.support ψ) ×ˢ L := by
  ext y
  change (finiteTest e L ψ y ≠ 0) ↔ (ψ (e y.1) ≠ 0 ∧ y.2 ∈ L)
  by_cases hy : y.2 ∈ L
  · rw [finiteTest_of_integral e L ψ y hy]
    simp only [hy, and_true]
  · simp [finiteTest_of_not_integral e L ψ y hy, hy]

variable [TopologicalSpace X] [TopologicalSpace O] [TopologicalSpace W]

theorem finiteTest_isLocallyConstant (e : X → W) (he : Continuous e) (L : Set O)
    (hL : IsClopen L) (ψ : W → ℝ) (hψ : IsLocallyConstant ψ) :
    IsLocallyConstant (finiteTest e L ψ) := by
  let f : LocallyConstant (X × O) ℝ :=
    ⟨fun y => ψ (e y.1), hψ.comp_continuous (he.comp continuous_fst)⟩
  exact (f.indicator (hL.preimage continuous_snd)).isLocallyConstant

theorem finiteTest_hasCompactSupport (e : X → W) (he : IsClosedEmbedding e) (L : Set O)
    (hLClosed : IsClosed L) (hLCompact : IsCompact L) (ψ : W → ℝ)
    (hψ : HasCompactSupport ψ) : HasCompactSupport (finiteTest e L ψ) := by
  have hK := (he.isCompact_preimage hψ.isCompact).prod hLCompact
  have hKClosed := ((isClosed_tsupport ψ).preimage he.continuous).prod hLClosed
  refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ hKClosed
  rw [support_finiteTest]
  rintro y ⟨hy₁, hy₂⟩
  exact ⟨subset_tsupport ψ hy₁, hy₂⟩

theorem finiteTest_measurable [MeasurableSpace (X × O)] [BorelSpace (X × O)]
    (e : X → W) (he : Continuous e) (L : Set O) (hL : IsClopen L) (ψ : W → ℝ)
    (hψ : IsLocallyConstant ψ) : Measurable (finiteTest e L ψ) :=
  (finiteTest_isLocallyConstant e he L hL ψ hψ).continuous.measurable

end FiniteTest

section AffineFiniteTest

variable {R X O V W : Type*} [Semiring R] [AddCommGroup V] [Module R V]
  [TopologicalSpace X] [TopologicalSpace O] [T2Space O] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [TopologicalSpace W]
  [MeasurableSpace (X × O)] [BorelSpace (X × O)]

/-- The affine pullback and compact-open lattice give a finite test with the
regularity asserted before the use of Weil's formula in Liu §13.3. -/
theorem affineFiniteTest_properties (ι : X → V) (hι : IsClosedEmbedding ι)
    (basisInv : V ≃ₜ W) (c : R) (z : V) (L : Set O)
    (hLOpen : IsOpen L) (hLCompact : IsCompact L) (ψ : W → ℝ)
    (hψ : IsLocallyConstant ψ) (hψCompact : HasCompactSupport ψ) :
    IsLocallyConstant (finiteTest (affineCoordinate ι basisInv c z) L ψ) ∧
      HasCompactSupport (finiteTest (affineCoordinate ι basisInv c z) L ψ) ∧
      Measurable (finiteTest (affineCoordinate ι basisInv c z) L ψ) := by
  let e := affineCoordinate ι basisInv c z
  have he : IsClosedEmbedding e := affineCoordinate_isClosedEmbedding ι hι basisInv c z
  have hLClosed := hLCompact.isClosed
  have hLC : IsClopen L := ⟨hLClosed, hLOpen⟩
  have hlocal := finiteTest_isLocallyConstant e he.continuous L hLC ψ hψ
  exact ⟨hlocal, finiteTest_hasCompactSupport e he L hLClosed hLCompact ψ hψCompact,
    hlocal.continuous.measurable⟩

end AffineFiniteTest

section Invariance

variable {R X O V W : Type*} [Semiring R] [AddCommGroup V] [Module R V]
  [TopologicalSpace V] [TopologicalSpace W]

/-- The fixed vector `z` gives equivariance at `T`; the original level also
preserves integrality off `T`. -/
theorem finiteTest_invariant (ι : X → V) (basisInv : V ≃ₜ W) (c : R) (z : V)
    (L : Set O) (ψ : W → ℝ) (gT : X → X) (gOff : O → O) (a : V →ₗ[R] V)
    (hι : ∀ y, ι (gT y) = a (ι y)) (hz : a z = z)
    (hL : ∀ y, gOff y ∈ L ↔ y ∈ L)
    (hψ : ∀ w, ψ (basisInv (a (basisInv.symm w))) = ψ w) (y : X × O) :
    finiteTest (affineCoordinate ι basisInv c z) L ψ (gT y.1, gOff y.2) =
      finiteTest (affineCoordinate ι basisInv c z) L ψ y := by
  by_cases hy : y.2 ∈ L
  · rw [finiteTest_of_integral _ _ _ _ ((hL _).2 hy),
      finiteTest_of_integral _ _ _ _ hy, affineCoordinate_equivariant ι basisInv c z gT a hι hz]
    exact hψ _
  · have hg : gOff y.2 ∉ L := fun h => hy ((hL _).1 h)
    rw [finiteTest_of_not_integral _ _ _ _ hg, finiteTest_of_not_integral _ _ _ _ hy]

end Invariance

end LiuMarkedAffineTest

#print axioms LiuMarkedAffineTest.affineFiniteTest_properties
#print axioms LiuMarkedAffineTest.finiteTest_invariant
#print axioms LiuMarkedAffineTest.finiteTest_of_integral
