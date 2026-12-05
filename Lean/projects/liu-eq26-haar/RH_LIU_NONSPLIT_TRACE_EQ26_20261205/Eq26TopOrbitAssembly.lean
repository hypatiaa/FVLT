import SemilocalInvariantHaar
import SemilocalUnitaryFactors

/-! The top floor in the original semilocal vector coordinates. Local split
and nonsplit orbit sections provide their own right-invariant fibre gauges. -/

open Matrix MeasureTheory Set
open Liu.FloorHaar LiuGluedFactors

namespace Liu.Eq26TopOrbit

variable {I T : Type*} [Fintype I] [DecidableEq I]
  {F : T → Type*} [∀ t, CommRing (F t)] [∀ t, TopologicalSpace (F t)]
  [∀ t, MeasurableSpace (F t)]

/-- Read a semilocal vector as one vector at each conjugation orbit of places. -/
abbrev TopFibre (P : ∀ t, Set (I → F t)) :=
  {x : I → ∀ t, F t // ∀ t, (fun i => x i t) ∈ P t}

/-- The measurable coordinates retain the original vector and only interchange
the order of the place and vector indices. -/
def fibreCoordinates (P : ∀ t, Set (I → F t)) : TopFibre P ≃ᵐ ∀ t, P t where
  toFun x t := ⟨fun i => x.val i t, x.property t⟩
  invFun y := ⟨fun i t => (y t).val i, fun t => (y t).property⟩
  left_inv x := Subtype.ext rfl
  right_inv y := funext fun t => Subtype.ext rfl
  measurable_toFun := measurable_pi_iff.mpr fun t =>
    (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_subtype_coe)).subtype_mk
  measurable_invFun := by
    have hm (i : I) (t : T) : Measurable (fun y : ∀ t, P t => (y t).val i) :=
      (measurable_pi_apply i).comp (measurable_subtype_coe.comp (measurable_pi_apply t))
    have hm' : Measurable (fun y : ∀ t, P t => fun i t => (y t).val i) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun t => hm i t
    exact hm'.subtype_mk

variable (S : ∀ t, Subgroup (Matrix I I (F t))ˣ)

/-- The semilocal matrix represented by the local group elements. -/
def topMatrix : (∀ t, S t) →* (Matrix I I (∀ t, F t))ˣ :=
  matrixUnitFactors.symm.toMonoidHom.comp
    { toFun := fun g t => g t
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

omit [∀ t, MeasurableSpace (F t)] in
@[simp] theorem topMatrix_factor (g : ∀ t, S t) (t : T) :
    matrixUnitFactors (topMatrix S g) t = (g t : (Matrix I I (F t))ˣ) := by
  change matrixUnitFactors (matrixUnitFactors.symm (fun t => (g t).val)) t = _
  rw [matrixUnitFactors.apply_symm_apply]

omit [∀ t, MeasurableSpace (F t)] in
/-- The specified local matrix subgroups cut out the image of the semilocal
matrix model. -/
theorem mem_range_topMatrix_iff (u : (Matrix I I (∀ t, F t))ˣ) :
    u ∈ Set.range (topMatrix S) ↔ ∀ t, matrixUnitFactors u t ∈ S t := by
  constructor
  · rintro ⟨g, rfl⟩ t
    rw [topMatrix_factor]
    exact (g t).property
  · intro hu
    let g (t : T) : S t := ⟨matrixUnitFactors u t, hu t⟩
    refine ⟨g, matrixUnitFactors.injective ?_⟩
    funext t
    exact topMatrix_factor S g t

omit [∀ t, MeasurableSpace (F t)] in
/-- For the local Gram subgroups the matrix range is precisely the original
semilocal Gram group, with the same marked vectors. -/
theorem mem_range_topMatrix_iff_markedGram [∀ t, StarRing (F t)] {M : Type*}
    (J : Matrix I I (∀ t, F t)) (marks : M → I → ∀ t, F t)
    (hS : ∀ (t : T) (u : (Matrix I I (F t))ˣ),
      u ∈ S t ↔ markedGram ((matrixFactors J) t) (modelMark marks t) u)
    (u : (Matrix I I (∀ t, F t))ˣ) :
    u ∈ Set.range (topMatrix S) ↔ markedGram J marks u := by
  rw [mem_range_topMatrix_iff, markedGram_factors_iff]
  exact forall_congr' fun t => hS t (matrixUnitFactors u t)

variable [∀ t, MeasurableSpace (Matrix I I (F t))ˣ]
  (P : ∀ t, Set (I → F t)) (z : I → ∀ t, F t)
  (H : ∀ t, Subgroup (S t)) (L : ∀ t, OrbitSection (H t) (P t))
  (hL : ∀ t (g : S t), ((L t).orbit g).val =
    (↑(g : (Matrix I I (F t))ˣ)⁻¹ : Matrix I I (F t)) *ᵥ (fun i => z i t))

/-- The actual vector `g⁻¹z` lies on the semilocal fibre by the local inverse
orbit identities. -/
def topInverseOrbit (g : ∀ t, S t) : TopFibre P :=
  ⟨(↑(topMatrix S g)⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z, by
    intro t
    have heq : (fun i => (((↑(topMatrix S g)⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z) i) t) =
        ((L t).orbit (g t)).val := by
      rw [hL]
      funext i
      rw [inverseOrbit_factors, topMatrix_factor]
    rw [heq]
    exact ((L t).orbit (g t)).property⟩

/-- Derive compatibility in the original inverse orbit from the matrix
factorization and the local orbit functions. -/
theorem topInverseOrbit_factors (g : ∀ t, S t) (t : T) :
    fibreCoordinates P (topInverseOrbit S P z H L hL g) t = (L t).orbit (g t) := by
  apply Subtype.ext
  funext i
  unfold fibreCoordinates topInverseOrbit
  change (((↑(topMatrix S g)⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z) i) t =
    ((L t).orbit (g t)).val i
  rw [inverseOrbit_factors, topMatrix_factor, hL]

/-- A single Borel section in the original semilocal coordinates, assembled
from the local sections. The stabilizer criterion is componentwise. -/
def topOrbitSection : OrbitSection (Subgroup.pi Set.univ H) (TopFibre P) where
  orbit := topInverseOrbit S P z H L hL
  lift y t := (L t).lift (fibreCoordinates P y t)
  orbit_measurable := by
    have h : Measurable (fun g : (∀ t, S t) => fun t => (L t).orbit (g t)) :=
      measurable_pi_iff.mpr fun t => (L t).orbit_measurable.comp (measurable_pi_apply t)
    convert (fibreCoordinates P).symm.measurable.comp h using 1
    funext g
    apply (fibreCoordinates P).injective
    funext t
    rw [topInverseOrbit_factors]
    exact (congrFun ((fibreCoordinates P).apply_symm_apply
      (fun t => (L t).orbit (g t))) t).symm
  lift_measurable := measurable_pi_iff.mpr fun t =>
    (L t).lift_measurable.comp ((measurable_pi_apply t).comp (fibreCoordinates P).measurable)
  right_inverse y := by
    apply (fibreCoordinates P).injective
    funext t
    rw [topInverseOrbit_factors, (L t).right_inverse]
  same_fibre g k := by
    constructor
    · intro h t _
      apply ((L t).same_fibre (g t) (k t)).mp
      simpa only [topInverseOrbit_factors] using congrArg (fun y => fibreCoordinates P y t) h
    · intro h
      apply (fibreCoordinates P).injective
      funext t
      rw [topInverseOrbit_factors, topInverseOrbit_factors]
      exact ((L t).same_fibre (g t) (k t)).mpr (h t (mem_univ t))

include P L hL in
/-- The product stabilizer is the stabilizer of the marked vector in the
semilocal matrix representation. -/
theorem mem_topStabilizer_iff (g : ∀ t, S t) :
    g ∈ Subgroup.pi Set.univ H ↔
      (↑(topMatrix S g)⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z = z := by
  let O := topOrbitSection S P z H L hL
  have h : g ∈ Subgroup.pi Set.univ H ↔ O.orbit g = O.orbit 1 := by
    rw [O.same_fibre g 1, inv_one, mul_one]
  rw [h, Subtype.ext_iff]
  change (↑(topMatrix S g)⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z =
    (↑(topMatrix S 1)⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z ↔ _
  rw [map_one, inv_one, Units.val_one, one_mulVec]

/-- In original vector coordinates the right action is multiplication by the
inverse matrix. Its value is independent of all chosen local lifts. -/
theorem topOrbitRight_val (g : ∀ t, S t) (y : TopFibre P) :
    (orbitRight (topOrbitSection S P z H L hL) g y).val =
      (↑(topMatrix S g)⁻¹ : Matrix I I (∀ t, F t)) *ᵥ y.val := by
  let O := topOrbitSection S P z H L hL
  have hy : (↑(topMatrix S (O.lift y))⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z = y.val :=
    congrArg Subtype.val (O.right_inverse y)
  change (↑(topMatrix S (O.lift y * g))⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z = _
  rw [map_mul, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, hy]

section Measure

variable [Fintype T] [∀ t, MeasurableMul₂ (S t)] [∀ t, MeasurableInv (S t)]
  (μ : ∀ t, Measure (P t)) [∀ t, SigmaFinite (μ t)]
  (hμ : ∀ t (g : S t), MeasurePreserving (orbitRight (L t) g) (μ t) (μ t))

omit [∀ t, MeasurableInv (S t)] in
include hμ in
/-- The product gauge on the original semilocal fibre is invariant under the
right action transported from the actual inverse orbit. -/
theorem topGauge_right_preserving (g : ∀ t, S t) :
    MeasurePreserving (orbitRight (topOrbitSection S P z H L hL) g)
      (semilocalOrbitMeasure μ (fibreCoordinates P))
      (semilocalOrbitMeasure μ (fibreCoordinates P)) :=
  semilocalOrbitMeasure_right_preserving (topOrbitSection S P z H L hL) L
    (fibreCoordinates P) (MonoidHom.id (∀ t, S t))
    (topInverseOrbit_factors S P z H L hL) μ hμ g

include hμ in
/-- The same gauge passed to the actual floor convolution supplies hν. -/
theorem topFloor_right_invariant (ρ : Measure (Subgroup.pi Set.univ H))
    [ρ.IsMulRightInvariant] [SFinite ρ] :
    (floorMeasure (topOrbitSection S P z H L hL) ρ
      (semilocalOrbitMeasure μ (fibreCoordinates P))).IsMulRightInvariant :=
  floorMeasure_semilocal_right_invariant (topOrbitSection S P z H L hL) L
    (fibreCoordinates P) (MonoidHom.id (∀ t, S t))
    (topInverseOrbit_factors S P z H L hL) μ hμ ρ

omit [Fintype I] [DecidableEq I] [∀ t, CommRing (F t)]
  [∀ t, MeasurableMul₂ (S t)] [∀ t, MeasurableInv (S t)]
  [∀ t, TopologicalSpace (F t)] [∀ t, MeasurableSpace (Matrix I I (F t))ˣ] in
/-- The local marked exceptions are null in the same measure used for hν. -/
theorem topGauge_chart_conull (good : ∀ t, Set (P t))
    (hgood : ∀ t, μ t (good t)ᶜ = 0) :
    semilocalOrbitMeasure μ (fibreCoordinates P)
      ((fibreCoordinates P) ⁻¹' Set.univ.pi good)ᶜ = 0 :=
  semilocalOrbitMeasure_chart_conull μ (fibreCoordinates P) good hgood

end Measure

#print axioms topInverseOrbit_factors
#print axioms mem_range_topMatrix_iff_markedGram
#print axioms mem_topStabilizer_iff
#print axioms topOrbitRight_val
#print axioms topGauge_right_preserving
#print axioms topFloor_right_invariant
#print axioms topGauge_chart_conull

end Liu.Eq26TopOrbit
