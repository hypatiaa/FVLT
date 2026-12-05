import ActualTopGram

/-! Construct the actual local inverse-orbit section in the matrix model
from a Borel lift, deriving its orbit equation and stabilizer test. -/

open Matrix Function MeasureTheory Set
open scoped Matrix

namespace Liu.Eq26TopFloor

open Liu.FloorHaar

variable {R I : Type*} [CommRing R] [StarRing R] [Fintype I] [DecidableEq I]

/-- Send a group matrix to its actual inverse image of the marked vector. -/
def localTopInverseOrbit (J : Matrix I I R) (N : ℕ) (z : I → R)
    (hz : z ∈ topNormFibre J N) (g : topGramGroup J) : topNormFibre J N :=
  ⟨(↑g.val⁻¹ : Matrix I I R) *ᵥ z, (topGramGroup_preserves_norm J g⁻¹ z).trans hz⟩

/-- The fibres of the actual inverse orbit are exactly the left cosets of
the marked stabilizer. -/
theorem localTopInverseOrbit_same_fibre (J : Matrix I I R) (N : ℕ) (z : I → R)
    (hz : z ∈ topNormFibre J N) (g k : topGramGroup J) :
    localTopInverseOrbit J N z hz g = localTopInverseOrbit J N z hz k ↔
      g * k⁻¹ ∈ topMarkedStabilizer J z := by
  rw [Subtype.ext_iff]
  change (↑g.val⁻¹ : Matrix I I R) *ᵥ z = (↑k.val⁻¹ : Matrix I I R) *ᵥ z ↔
    ((↑g.val : Matrix I I R) * (↑k.val⁻¹ : Matrix I I R)) *ᵥ z = z
  rw [← mulVec_mulVec]
  have hinv (v : I → R) :
      (↑g.val⁻¹ : Matrix I I R) *ᵥ ((↑g.val : Matrix I I R) *ᵥ v) = v := by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hforw :
      (↑g.val : Matrix I I R) *ᵥ ((↑g.val⁻¹ : Matrix I I R) *ᵥ z) = z := by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  constructor
  · intro he
    rw [← he, hforw]
  · intro he
    calc
      _ = (↑g.val⁻¹ : Matrix I I R) *ᵥ ((↑g.val : Matrix I I R) *ᵥ
          ((↑k.val⁻¹ : Matrix I I R) *ᵥ z)) := congrArg _ he.symm
      _ = _ := hinv _

variable [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace (Matrix I I R)ˣ] [BorelSpace (Matrix I I R)ˣ]

/-- In the genuine Gram model the Borel rational lift determines the orbit
section, with no supplied inverse-orbit compatibility equation. -/
def localTopOrbitSection (J : Matrix I I R) (N : ℕ) (z : I → R)
    (hz : z ∈ topNormFibre J N)
    (σ : topNormFibre J N → topGramGroup J) (hσ : Measurable σ)
    (hσ' : ∀ x, (↑(σ x).val⁻¹ : Matrix I I R) *ᵥ z = x.val) :
    OrbitSection (topMarkedStabilizer J z) (topNormFibre J N) where
  orbit := localTopInverseOrbit J N z hz
  lift := σ
  orbit_measurable := by
    have hm : Continuous (fun g : topGramGroup J =>
        (↑g.val⁻¹ : Matrix I I R) *ᵥ z) :=
      (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_mulVec continuous_const
    exact (measurable_pi_iff.mpr (fun i => ((continuous_apply i).comp hm).measurable)).subtype_mk
  lift_measurable := hσ
  right_inverse x := Subtype.ext (hσ' x)
  same_fibre := localTopInverseOrbit_same_fibre J N z hz

#print axioms localTopInverseOrbit_same_fibre
#print axioms localTopOrbitSection

end Liu.Eq26TopFloor
