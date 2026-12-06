import LocalTopOrbitSection
import MarkedNonsplitOrbitSection
import OrbitSectionMatrixTopology
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! Transfer the total Borel sections from Hermitian lifts to Liu's matrix
orbit. Both local types use the original Gram matrix and marked vector. -/

open Matrix MeasureTheory Set Topology LiuOrbitalSection
open scoped Matrix

namespace Liu.Eq26TopFloor

open Liu.FloorHaar

variable {R I : Type*} [CommRing R] [StarRing R] [Fintype I] [DecidableEq I]

/-- The Hermitian form of the supplied marked Gram matrix. -/
def markedHermitian (J : Matrix I I R) : HermitianForm R (I → R) :=
  Matrix.toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) J

theorem markedHermitian_apply (J : Matrix I I R) (x y : I → R) :
    markedHermitian J x y = star x ⬝ᵥ (J *ᵥ y) := by
  simp only [markedHermitian, Matrix.toLinearMapₛₗ₂'_apply, starRingEnd_apply,
    RingHom.id_apply, smul_eq_mul, Pi.star_apply, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem markedHermitian_isSymm (J : Matrix I I R) (hJ : Jᴴ = J) :
    (markedHermitian J).IsSymm := by
  rw [LinearMap.isSymm_iff_basis (Pi.basisFun R I)]
  intro i j
  have h := congrFun (congrFun hJ j) i
  simpa [markedHermitian, Pi.basisFun_apply] using h

theorem markedFibre_norm (J : Matrix I I R) (N : ℕ) {z : I → R}
    (hz : z ∈ topNormFibre J N) : markedHermitian J z z = -(N : R) := by
  rw [markedHermitian_apply]
  exact hz

theorem markedHermitian_mulVec (J A : Matrix I I R) (x y : I → R) :
    markedHermitian J (A *ᵥ x) (A *ᵥ y) = markedHermitian (Aᴴ * J * A) x y := by
  simp only [markedHermitian_apply]
  have hs : star (A *ᵥ x) = A.map star *ᵥ star x := by
    ext j
    simp [Matrix.mulVec, dotProduct, star_mul, mul_comm]
  rw [hs, dotProduct_comm (A.map star *ᵥ star x),
    ← dotProduct_transpose_mulVec (A.map star), mulVec_mulVec, mulVec_mulVec]
  rfl

/-- A linear isometry, represented by its matrix and inverse matrix. -/
noncomputable def markedLiftUnit (J : Matrix I I R) (g : HermitianLift (markedHermitian J)) :
    (Matrix I I R)ˣ :=
  Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom (LinearMap.GeneralLinearGroup.ofLinearEquiv g.1)

theorem markedLiftUnit_mulVec (J : Matrix I I R) (g : HermitianLift (markedHermitian J))
    (x : I → R) : (markedLiftUnit J g : Matrix I I R) *ᵥ x = g.1 x := by
  rw [← Matrix.toLinAlgEquiv'_apply]
  change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' g.1.toLinearMap) x = g.1 x
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  rfl

theorem markedLiftUnit_inv_mulVec (J : Matrix I I R) (g : HermitianLift (markedHermitian J))
    (x : I → R) : (↑((markedLiftUnit J g)⁻¹) : Matrix I I R) *ᵥ x = g.1.symm x := by
  rw [← Matrix.toLinAlgEquiv'_apply]
  change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' g.1.symm.toLinearMap) x = g.1.symm x
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  rfl

/-- The same lift lands in the original matrix Gram group. -/
noncomputable def markedMatrixLift (J : Matrix I I R) (g : HermitianLift (markedHermitian J)) :
    topGramGroup J := by
  refine ⟨markedLiftUnit J g, ?_⟩
  change (markedLiftUnit J g : Matrix I I R)ᴴ * J * (markedLiftUnit J g : Matrix I I R) = J
  let A : Matrix I I R := markedLiftUnit J g
  apply (Matrix.toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R)).injective
  change markedHermitian (Aᴴ * J * A) = markedHermitian J
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [← markedHermitian_mulVec]
  simpa only [A, markedLiftUnit_mulVec] using g.property x y

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_markedHermitian [ContinuousStar R] (J : Matrix I I R) :
    Continuous (fun p : (I → R) × (I → R) => markedHermitian J p.1 p.2) := by
  simp only [markedHermitian_apply]
  exact (continuous_star.comp continuous_fst).dotProduct (continuous_const.matrix_mulVec continuous_snd)

theorem continuous_markedMatrixLift (J : Matrix I I R) : Continuous (markedMatrixLift J) := by
  have h := (liftMatrices_isEmbedding (markedHermitian J)).continuous
  have hu : Continuous (markedLiftUnit J) := Units.continuous_iff.mpr
    ⟨continuous_fst.comp h, continuous_snd.comp h⟩
  exact hu.subtype_mk _

variable [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace (Matrix I I R)ˣ] [BorelSpace (Matrix I I R)ˣ]

section Transport

variable (J : Matrix I I R) (N : ℕ) (β : R) (hβ : β = -(N : R))

private def matrixToNormQuadric (x : topNormFibre J N) : normQuadric (markedHermitian J) β :=
  ⟨x.val, (markedFibre_norm J N x.property).trans hβ.symm⟩

/-- Turn a Borel section of the corresponding Hermitian lift into a section
of the literal matrix inverse-orbit map. -/
noncomputable def matrixOrbitSectionOfLift (z : I → R) (hz : z ∈ topNormFibre J N)
    [MeasurableSpace (HermitianLift (markedHermitian J))] [BorelSpace (HermitianLift (markedHermitian J))]
    (s : normQuadric (markedHermitian J) β → HermitianLift (markedHermitian J))
    (hs : Measurable s)
    (hsOrbit : ∀ x, inverseOrbit z ((markedFibre_norm J N hz).trans hβ.symm) (s x) = x) :
    OrbitSection (topMarkedStabilizer J z) (topNormFibre J N) := by
  have hq : Measurable (matrixToNormQuadric J N β hβ) := measurable_subtype_coe.subtype_mk
  refine localTopOrbitSection J N z hz (markedMatrixLift J ∘ s ∘ matrixToNormQuadric J N β hβ)
    ((continuous_markedMatrixLift J).measurable.comp (hs.comp hq)) ?_
  intro a
  change (↑((markedLiftUnit J (s (matrixToNormQuadric J N β hβ a)))⁻¹) : Matrix I I R) *ᵥ z = a.val
  rw [markedLiftUnit_inv_mulVec]
  exact congrArg Subtype.val (hsOrbit (matrixToNormQuadric J N β hβ a))

end Transport

variable [IsOpenUnits R] [ContinuousStar R] [SecondCountableTopology R]

/-- The split phase charts supply a total Borel section in the original
marked matrix coordinates. -/
theorem exists_matrixOrbitSection_split {K : Type*} [Field K] [CharZero K]
    (ξ : R ≃+* K × K) (hξ : ∀ r : R, ξ (star r) = (ξ r).swap)
    (J : Matrix I I R) (hJ : Jᴴ = J) (N : ℕ) (hN : IsUnit (-(N : R)))
    (z : I → R) (hz : z ∈ topNormFibre J N) :
    ∃ O : OrbitSection (topMarkedStabilizer J z) (topNormFibre J N),
      ∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix I I R) *ᵥ z := by
  let _ : MeasurableSpace (HermitianLift (markedHermitian J)) := borel _
  let _ : BorelSpace (HermitianLift (markedHermitian J)) := ⟨rfl⟩
  obtain ⟨q, hq⟩ := hN
  have hzq : markedHermitian J z z = (q : R) := by
    rw [hq, markedHermitian_apply]
    exact hz
  obtain ⟨s, hs, hsOrbit⟩ := measurable_inverseOrbit_split_section ξ hξ
    (markedHermitian J) (continuous_markedHermitian J) (markedHermitian_isSymm J hJ) q z hzq
  exact ⟨matrixOrbitSectionOfLift J N (q : R) hq z hz s hs hsOrbit, fun _ => rfl⟩

/-- The field phase charts supply a total Borel section in the original
marked matrix coordinates. -/
theorem exists_matrixOrbitSection_field {K : Type*} [Field K] [CharZero K] [StarRing K]
    [TopologicalSpace K] [IsTopologicalRing K] [IsOpenUnits K] [ContinuousStar K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (Matrix I I K)ˣ] [BorelSpace (Matrix I I K)ˣ]
    (J : Matrix I I K) (hJ : Jᴴ = J) (N : ℕ) (hN : N ≠ 0)
    (z : I → K) (hz : z ∈ topNormFibre J N) :
    ∃ O : OrbitSection (topMarkedStabilizer J z) (topNormFibre J N),
      ∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix I I K) *ᵥ z := by
  let _ : MeasurableSpace (HermitianLift (markedHermitian J)) := borel _
  let _ : BorelSpace (HermitianLift (markedHermitian J)) := ⟨rfl⟩
  let q : Kˣ := Units.mk0 (-(N : K)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hN))
  have hzq : markedHermitian J z z = (q : K) := by
    rw [markedHermitian_apply]
    exact hz
  obtain ⟨s, hs, hsOrbit⟩ := measurable_inverseOrbit_field_section
    (markedHermitian J) (continuous_markedHermitian J) (markedHermitian_isSymm J hJ) q z hzq
  exact ⟨matrixOrbitSectionOfLift J N (q : K) rfl z hz s hs hsOrbit, fun _ => rfl⟩

#print axioms markedMatrixLift
#print axioms continuous_markedMatrixLift
#print axioms exists_matrixOrbitSection_split
#print axioms exists_matrixOrbitSection_field

end Liu.Eq26TopFloor
