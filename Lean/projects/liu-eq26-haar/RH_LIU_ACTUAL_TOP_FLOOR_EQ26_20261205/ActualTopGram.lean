import Eq26TopOrbitAssembly
import TraceOrbitGlue

/-! The literal matrix groups, norm -N fibre, and marked stabilizer
used at the top floor. -/

open Matrix Function MeasureTheory Set
open scoped Matrix

namespace Liu.Eq26TopFloor

open Liu.FloorHaar

section Gram

variable {R I : Type*} [CommRing R] [StarRing R] [Fintype I] [DecidableEq I]

/-- The unitary group of the residual Gram matrix at the top floor. -/
def topGramGroup (J : Matrix I I R) : Subgroup (Matrix I I R)ˣ where
  carrier := {u | (↑u : Matrix I I R)ᴴ * J * (↑u : Matrix I I R) = J}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (↑a : Matrix I I R)ᴴ * J * (↑a : Matrix I I R) = J at ha
    change (↑b : Matrix I I R)ᴴ * J * (↑b : Matrix I I R) = J at hb
    change (↑(a*b) : Matrix I I R)ᴴ * J * (↑(a*b) : Matrix I I R) = J
    calc
      _ = (↑b : Matrix I I R)ᴴ * ((↑a : Matrix I I R)ᴴ * J * (↑a : Matrix I I R)) *
          (↑b : Matrix I I R) := by simp only [Units.val_mul, conjTranspose_mul, mul_assoc]
      _ = J := by rw [ha, hb]
  inv_mem' := by
    intro a ha
    change (↑a : Matrix I I R)ᴴ * J * (↑a : Matrix I I R) = J at ha
    change (↑a⁻¹ : Matrix I I R)ᴴ * J * (↑a⁻¹ : Matrix I I R) = J
    calc
      _ = (↑a⁻¹ : Matrix I I R)ᴴ *
          ((↑a : Matrix I I R)ᴴ * J * (↑a : Matrix I I R)) *
          (↑a⁻¹ : Matrix I I R) := by rw [ha]
      _ = ((↑(a*a⁻¹) : Matrix I I R)ᴴ) * J * (↑(a*a⁻¹) : Matrix I I R) := by
        simp only [Units.val_mul, conjTranspose_mul, mul_assoc]
      _ = J := by simp

/-- The marked last vector is fixed by the terminal subgroup. -/
def topMarkedStabilizer (J : Matrix I I R) (z : I → R) : Subgroup (topGramGroup J) where
  carrier := {u | (↑u.val : Matrix I I R) *ᵥ z = z}
  one_mem' := by change (1 : Matrix I I R) *ᵥ z = z; exact one_mulVec z
  mul_mem' := by
    intro a b ha hb
    change (↑a.val : Matrix I I R) *ᵥ z = z at ha
    change (↑b.val : Matrix I I R) *ᵥ z = z at hb
    change ((↑a.val : Matrix I I R) * (↑b.val : Matrix I I R)) *ᵥ z = z
    rw [← mulVec_mulVec, hb, ha]
  inv_mem' := by
    intro a ha
    change (↑a.val : Matrix I I R) *ᵥ z = z at ha
    change (↑a.val⁻¹ : Matrix I I R) *ᵥ z = z
    calc
      _ = (↑a.val⁻¹ : Matrix I I R) *ᵥ ((↑a.val : Matrix I I R) *ᵥ z) :=
        congrArg _ ha.symm
      _ = z := by rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

/-- The original last-vector fibre over the coefficient ring of one orbit. -/
def topNormFibre (J : Matrix I I R) (N : ℕ) : Set (I → R) :=
  {x | (star x) ⬝ᵥ (J *ᵥ x) = -(N : R)}

theorem topGramGroup_preserves_norm (J : Matrix I I R) (g : topGramGroup J) (x : I → R) :
    let u : Matrix I I R := ↑g.val
    (star (u *ᵥ x)) ⬝ᵥ (J *ᵥ (u *ᵥ x)) = (star x) ⬝ᵥ (J *ᵥ x) := by
  let u : Matrix I I R := ↑g.val
  have h : uᴴ * J * u = J := g.property
  change (star (u *ᵥ x)) ⬝ᵥ (J *ᵥ (u *ᵥ x)) = _
  have hs : star (u *ᵥ x) = u.map star *ᵥ star x := by
    ext j
    simp [Matrix.mulVec, dotProduct, star_mul, mul_comm]
  rw [hs, dotProduct_comm (u.map star *ᵥ star x),
    ← dotProduct_transpose_mulVec (u.map star), mulVec_mulVec, mulVec_mulVec]
  change (star x) ⬝ᵥ ((uᴴ * J * u) *ᵥ x) = _
  rw [h]

end Gram

section Transport

variable {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Y]
  {H : Subgroup G}

/-- Move the local section through its actual norm-fibre equivalence. -/
def transportOrbitSection (O : OrbitSection H X) (e : X ≃ᵐ Y) : OrbitSection H Y where
  orbit := e ∘ O.orbit
  lift := O.lift ∘ e.symm
  orbit_measurable := e.measurable.comp O.orbit_measurable
  lift_measurable := O.lift_measurable.comp e.symm.measurable
  right_inverse y := by simp [O.right_inverse]
  same_fibre g k := by
    change e (O.orbit g) = e (O.orbit k) ↔ _
    exact (e.injective.eq_iff).trans (O.same_fibre g k)

theorem orbitRight_transport (O : OrbitSection H X) (e : X ≃ᵐ Y) (g : G) :
    e ∘ orbitRight O g = orbitRight (transportOrbitSection O e) g ∘ e := by
  funext x
  change e (O.orbit (O.lift x * g)) = e (O.orbit (O.lift (e.symm (e x)) * g))
  rw [e.symm_apply_apply]

/-- The explicit measured coordinate identification retains local invariance and
marked nullity on the original orbit. -/
theorem transferPlaceWitness (O : OrbitSection H X) (e : X ≃ᵐ Y)
    (ρ : Measure Y) [SigmaFinite ρ]
    (hinv : ∀ g, MeasurePreserving (orbitRight (transportOrbitSection O e) g) ρ ρ)
    (bad : Set Y) (hbad : ρ bad = 0) :
    let ν := Measure.map e.symm ρ
    SigmaFinite ν ∧ ν (e ⁻¹' bad) = 0 ∧
      ∀ g, MeasurePreserving (orbitRight O g) ν ν := by
  dsimp only
  refine ⟨e.symm.sigmaFinite_map, ?_, ?_⟩
  · rw [e.symm.map_apply]
    simpa only [← preimage_comp, e.self_comp_symm, preimage_id] using hbad
  · intro g
    have hc : orbitRight O g ∘ e.symm = e.symm ∘ orbitRight (transportOrbitSection O e) g := by
      funext y
      apply e.injective
      simpa only [Function.comp_apply, e.apply_symm_apply] using
        congrFun (orbitRight_transport O e g) (e.symm y)
    have hm : Measurable (orbitRight O g) := by
      have heq : orbitRight O g = e.symm ∘ orbitRight (transportOrbitSection O e) g ∘ e := by
        funext y
        apply e.injective
        simpa only [Function.comp_apply, e.apply_symm_apply] using congrFun
          (orbitRight_transport O e g) y
      rw [heq]
      exact e.symm.measurable.comp ((hinv g).measurable.comp e.measurable)
    refine ⟨hm, ?_⟩
    rw [Measure.map_map hm e.symm.measurable, hc, ← Measure.map_map e.symm.measurable (hinv g).measurable,
      (hinv g).map_eq]

end Transport

#print axioms topGramGroup_preserves_norm
#print axioms orbitRight_transport
#print axioms transferPlaceWitness

end Liu.Eq26TopFloor
