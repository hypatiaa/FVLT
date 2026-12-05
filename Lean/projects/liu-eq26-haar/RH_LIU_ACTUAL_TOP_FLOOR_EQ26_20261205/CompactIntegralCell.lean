import Eq26TopOrbitAssembly

/-! The mass-one cell is the integral stabilizer in the original glued lattice basis. -/

open Function Matrix MeasureTheory MeasureTheory.Measure Set Topology TopologicalSpace
open Liu.FloorHaar LiuGluedFactors
open scoped Matrix Pointwise

namespace Liu.Eq26TopOrbit

section IntegralMatrixUnits

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [TopologicalSpace R]

omit [Fintype I] [DecidableEq I] in
/-- The compact box of matrices with entries in the given integer subring. -/
private theorem isCompact_integralMatrixBox (O : Subring R)
    (hO : IsCompact (O : Set R)) :
    IsCompact {M : Matrix I I R | ∀ i j, M i j ∈ O} :=
  isCompact_pi_infinite fun _ : I => isCompact_pi_infinite fun _ : I => hO

/-- Both entries and inverse entries are integral. The graph-of-inverse
embedding into the product of two compact boxes gives compactness. -/
theorem isCompact_integralMatrixUnits [T2Space R] [IsTopologicalRing R]
    (O : Subring R) (hO : IsCompact (O : Set R)) :
    IsCompact {u : (Matrix I I R)ˣ | integralMatrixUnit O u} := by
  let C : Set (Matrix I I R) := {M | ∀ i j, M i j ∈ O}
  have hC : IsCompact C := isCompact_integralMatrixBox O hO
  let D : Set (Matrix I I R)ᵐᵒᵖ := MulOpposite.unop ⁻¹' C
  have hD : IsCompact D := MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hC
  have hprod : IsCompact (C ×ˢ D) := hC.prod hD
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage hprod

/-- The integral matrix units are open when the chosen integer subring is open. -/
theorem isOpen_integralMatrixUnits (O : Subring R) (hO : IsOpen (O : Set R)) :
    IsOpen {u : (Matrix I I R)ˣ | integralMatrixUnit O u} := by
  let C : Set (Matrix I I R) := {M | ∀ i j, M i j ∈ O}
  have hC : IsOpen C := by
    have h : C = ⋂ i : I, ⋂ j : I, {M : Matrix I I R | M i j ∈ O} := by
      ext M
      simp [C]
    rw [h]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hO.preimage (continuous_id.matrix_elem i j)
  exact (hC.preimage Units.continuous_val).inter (hC.preimage Units.continuous_coe_inv)

omit [TopologicalSpace R] in
/-- Integral preservation in both directions is exactly lattice stabilization. -/
theorem integralMatrixUnit_iff_lattice (O : Subring R) (u : (Matrix I I R)ˣ) :
    integralMatrixUnit O u ↔
      (∀ x : I → R, (∀ i, x i ∈ O) → ∀ i, ((↑u : Matrix I I R) *ᵥ x) i ∈ O) ∧
      (∀ x : I → R, (∀ i, x i ∈ O) → ∀ i, ((↑u⁻¹ : Matrix I I R) *ᵥ x) i ∈ O) := by
  unfold integralMatrixUnit
  rw [integralMatrix_iff_maps, integralMatrix_iff_maps]

end IntegralMatrixUnits

section StabilizerCell

variable {I R H : Type*} [Fintype I] [DecidableEq I] [CommRing R] [TopologicalSpace R]
  [Group H] [TopologicalSpace H]

/-- The original lattice stabilizer intersected with the chosen group H. -/
def integralStabilizerSet (φ : H →* (Matrix I I R)ˣ) (O : Subring R) : Set H :=
  {h | integralMatrixUnit O (φ h)}

omit [TopologicalSpace R] [TopologicalSpace H] in
theorem one_mem_integralStabilizerSet (φ : H →* (Matrix I I R)ˣ) (O : Subring R) :
    1 ∈ integralStabilizerSet φ O := by
  change integralMatrixUnit O (φ 1)
  rw [map_one, integralMatrixUnit, inv_one, Units.val_one]
  constructor <;> intro i j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

omit [TopologicalSpace R] [TopologicalSpace H] in
theorem integralStabilizerSet_inv (φ : H →* (Matrix I I R)ˣ) (O : Subring R) :
    (integralStabilizerSet φ O)⁻¹ = integralStabilizerSet φ O := by
  ext h
  change integralMatrixUnit O (φ h⁻¹) ↔ integralMatrixUnit O (φ h)
  rw [map_inv, integralMatrixUnit, integralMatrixUnit, inv_inv, and_comm]

/-- The normalizing cell has positive Haar mass since it is compact, open, and
contains the identity. Both tests are made in the original glued lattice basis. -/
def integralStabilizerPositiveCompact [T2Space R] [IsTopologicalRing R]
    (φ : H →* (Matrix I I R)ˣ) (O : Subring R) (hφ : IsClosedEmbedding φ)
    (hcompact : IsCompact (O : Set R)) (hopen : IsOpen (O : Set R)) : PositiveCompacts H where
  carrier := integralStabilizerSet φ O
  isCompact' := hφ.isCompact_preimage (isCompact_integralMatrixUnits O hcompact)
  interior_nonempty' := by
    have ho : IsOpen (integralStabilizerSet φ O) :=
      (isOpen_integralMatrixUnits O hopen).preimage hφ.continuous
    rw [ho.interior_eq]
    exact ⟨1, one_mem_integralStabilizerSet φ O⟩

@[simp] theorem mem_integralStabilizerPositiveCompact [T2Space R] [IsTopologicalRing R]
    (φ : H →* (Matrix I I R)ˣ) (O : Subring R) (hφ : IsClosedEmbedding φ)
    (hcompact : IsCompact (O : Set R)) (hopen : IsOpen (O : Set R)) (h : H) :
    h ∈ integralStabilizerPositiveCompact φ O hφ hcompact hopen ↔ integralMatrixUnit O (φ h) :=
  Iff.rfl

theorem integralStabilizerPositiveCompact_inv [T2Space R] [IsTopologicalRing R]
    (φ : H →* (Matrix I I R)ˣ) (O : Subring R) (hφ : IsClosedEmbedding φ)
    (hcompact : IsCompact (O : Set R)) (hopen : IsOpen (O : Set R)) :
    (↑(integralStabilizerPositiveCompact φ O hφ hcompact hopen) : Set H)⁻¹ =
      (↑(integralStabilizerPositiveCompact φ O hφ hcompact hopen) : Set H) :=
  integralStabilizerSet_inv φ O

end StabilizerCell

section Semilocal

variable {I T M : Type*} [Fintype I] [DecidableEq I]
  {F : T → Type*} [∀ t, CommRing (F t)] [∀ t, TopologicalSpace (F t)]
  [∀ t, T2Space (F t)] [∀ t, IsTopologicalRing (F t)]

omit [∀ t, T2Space (F t)] [∀ t, IsTopologicalRing (F t)] in
/-- The semilocal integer subring is the compact product of the local integer rings. -/
theorem productIntegerRing_compact (O : ∀ t, Subring (F t))
    (hO : ∀ t, IsCompact (O t : Set (F t))) :
    IsCompact (productSubring O : Set (∀ t, F t)) :=
  isCompact_pi_infinite hO

omit [∀ t, T2Space (F t)] [∀ t, IsTopologicalRing (F t)] in
/-- Finiteness of Liu's place set makes the product integer subring open. -/
theorem productIntegerRing_open [Finite T] (O : ∀ t, Subring (F t))
    (hO : ∀ t, IsOpen (O t : Set (F t))) :
    IsOpen (productSubring O : Set (∀ t, F t)) := by
  have he : (productSubring O : Set (∀ t, F t)) =
      ⋂ t : T, {x : ∀ t, F t | x t ∈ O t} := by ext x; simp [productSubring]
  rw [he]
  exact isOpen_iInter_of_finite fun t => (hO t).preimage (continuous_apply t)

variable (S : ∀ t, Subgroup (Matrix I I (F t))ˣ)

omit [∀ t, T2Space (F t)] [∀ t, IsTopologicalRing (F t)] in
/-- The product matrix model embeds as a closed subgroup as soon as all the
local matrix groups are closed. -/
theorem topMatrix_isClosedEmbedding
    (hS : ∀ t, IsClosed (S t : Set (Matrix I I (F t))ˣ)) :
    IsClosedEmbedding (topMatrix S) := by
  exact matrixUnitFactors.toHomeomorph.symm.isClosedEmbedding.comp
    (IsClosedEmbedding.piMap fun t => (hS t).isClosedEmbedding_subtypeVal)

/-- The terminal compact is cut out on the product stabilizer by the original
semilocal integral test. Individual integrality is equivalent to that test. -/
def topIntegralStabilizerPositiveCompact [Finite T] (H : ∀ t, Subgroup (S t))
    (O : ∀ t, Subring (F t))
    (hS : ∀ t, IsClosed (S t : Set (Matrix I I (F t))ˣ))
    (hH : IsClosed (Subgroup.pi Set.univ H : Set (∀ t, S t)))
    (hcompact : ∀ t, IsCompact (O t : Set (F t)))
    (hopen : ∀ t, IsOpen (O t : Set (F t))) :
    PositiveCompacts (Subgroup.pi Set.univ H) :=
  integralStabilizerPositiveCompact ((topMatrix S).comp (Subgroup.pi Set.univ H).subtype)
    (productSubring O) ((topMatrix_isClosedEmbedding S hS).comp hH.isClosedEmbedding_subtypeVal)
    (productIntegerRing_compact O hcompact) (productIntegerRing_open O hopen)

theorem mem_topIntegralStabilizerPositiveCompact [Finite T] (H : ∀ t, Subgroup (S t))
    (O : ∀ t, Subring (F t))
    (hS : ∀ t, IsClosed (S t : Set (Matrix I I (F t))ˣ))
    (hH : IsClosed (Subgroup.pi Set.univ H : Set (∀ t, S t)))
    (hcompact : ∀ t, IsCompact (O t : Set (F t)))
    (hopen : ∀ t, IsOpen (O t : Set (F t)))
    (g : Subgroup.pi Set.univ H) :
    g ∈ topIntegralStabilizerPositiveCompact S H O hS hH hcompact hopen ↔
       ∀ t, integralMatrixUnit (O t) (g.val t : (Matrix I I (F t))ˣ) := by
  change integralMatrixUnit (productSubring O) (topMatrix S g.val) ↔ _
  rw [integralMatrixUnit_factors_iff]
  simp only [topMatrix_factor]

theorem topIntegralStabilizerPositiveCompact_inv [Finite T] (H : ∀ t, Subgroup (S t))
    (O : ∀ t, Subring (F t))
    (hS : ∀ t, IsClosed (S t : Set (Matrix I I (F t))ˣ))
    (hH : IsClosed (Subgroup.pi Set.univ H : Set (∀ t, S t)))
    (hcompact : ∀ t, IsCompact (O t : Set (F t)))
    (hopen : ∀ t, IsOpen (O t : Set (F t))) :
    (↑(topIntegralStabilizerPositiveCompact S H O hS hH hcompact hopen) :
      Set (Subgroup.pi Set.univ H))⁻¹ =
    (↑(topIntegralStabilizerPositiveCompact S H O hS hH hcompact hopen) :
      Set (Subgroup.pi Set.univ H)) :=
  integralStabilizerSet_inv ((topMatrix S).comp (Subgroup.pi Set.univ H).subtype) (productSubring O)

end Semilocal

section ClosedStabilizer

variable {I T M : Type*} [Fintype I] [DecidableEq I]
  {F : T → Type*} [∀ t, CommRing (F t)] [∀ t, TopologicalSpace (F t)]
  [∀ t, T2Space (F t)] [∀ t, IsTopologicalRing (F t)]
  [∀ t, MeasurableSpace (F t)] [∀ t, MeasurableSpace (Matrix I I (F t))ˣ]

/-- The literal Gram-isometry equation defines a closed set of matrix units. -/
theorem isClosed_unitaryGram {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] [ContinuousStar R]
    (J : Matrix I I R) :
    IsClosed {u : (Matrix I I R)ˣ | (u : Matrix I I R)ᴴ * J * (u : Matrix I I R) = J} := by
  have ht : Continuous (fun u : (Matrix I I R)ˣ =>
      (↑u : Matrix I I R)ᴴ * J * (↑u : Matrix I I R)) :=
    (Units.continuous_val.matrix_conjTranspose.mul continuous_const).mul Units.continuous_val
  exact isClosed_singleton.preimage ht

/-- The equations defining the original marked unitary group are closed. -/
theorem isClosed_markedGram {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] [ContinuousStar R]
    (J : Matrix I I R) (z : M → I → R) :
    IsClosed {u | markedGram J z u} := by
  have hv (m : M) : Continuous fun u : (Matrix I I R)ˣ => (↑u : Matrix I I R) *ᵥ z m :=
    Units.continuous_val.matrix_mulVec continuous_const
  have he : {u | markedGram J z u} =
      {u : (Matrix I I R)ˣ | (↑u : Matrix I I R)ᴴ * J * (↑u : Matrix I I R) = J} ∩
        ⋂ m, {u : (Matrix I I R)ˣ | (↑u : Matrix I I R) *ᵥ z m = z m} := by
    ext u
    simp [markedGram]
  rw [he]
  exact (isClosed_unitaryGram J).inter
    (isClosed_iInter fun m => isClosed_singleton.preimage (hv m))

variable (S : ∀ t, Subgroup (Matrix I I (F t))ˣ)
  (P : ∀ t, Set (I → F t)) (z : I → ∀ t, F t)
  (H : ∀ t, Subgroup (S t)) (L : ∀ t, OrbitSection (H t) (P t))
  (hL : ∀ t (g : S t), ((L t).orbit g).val =
    (↑(g : (Matrix I I (F t))ˣ)⁻¹ : Matrix I I (F t)) *ᵥ (fun i => z i t))

include P L hL in
/-- The terminal stabilizer is closed by its literal matrix equation. -/
theorem topStabilizer_isClosed : IsClosed (Subgroup.pi Set.univ H : Set (∀ t, S t)) := by
  have ht : Continuous (topMatrix S) :=
    matrixUnitFactors.toHomeomorph.symm.continuous.comp
      (continuous_pi fun t => continuous_subtype_val.comp (continuous_apply t))
  have hv : Continuous (fun g : ∀ t, S t =>
      (↑(topMatrix S g)⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z) :=
    (Units.continuous_coe_inv.comp ht).matrix_mulVec continuous_const
  have he : (Subgroup.pi Set.univ H : Set (∀ t, S t)) =
      {g | (↑(topMatrix S g)⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z = z} := by
    ext g
    exact mem_topStabilizer_iff S P z H L hL g
  rw [he]
  exact isClosed_singleton.preimage hv

include P L hL in
/-- The normalizing compact maps onto the original semilocal integral
stabilizer, with the actual terminal vector and glued integral ring. -/
theorem topIntegralStabilizer_image [Finite T] (O : ∀ t, Subring (F t))
    (hS : ∀ t, IsClosed (S t : Set (Matrix I I (F t))ˣ))
    (hcompact : ∀ t, IsCompact (O t : Set (F t)))
    (hopen : ∀ t, IsOpen (O t : Set (F t))) :
    (fun g : Subgroup.pi Set.univ H => topMatrix S g.val) ''
        (topIntegralStabilizerPositiveCompact S H O hS
          (topStabilizer_isClosed S P z H L hL) hcompact hopen : Set (Subgroup.pi Set.univ H)) =
      {u | u ∈ Set.range (topMatrix S) ∧
        (↑u⁻¹ : Matrix I I (∀ t, F t)) *ᵥ z = z ∧ integralMatrixUnit (productSubring O) u} := by
  ext u
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g.val, rfl⟩, (mem_topStabilizer_iff S P z H L hL g.val).1 g.property, hg⟩
  · rintro ⟨⟨g, rfl⟩, hg, hi⟩
    exact ⟨⟨g, (mem_topStabilizer_iff S P z H L hL g).2 hg⟩, hi, rfl⟩

end ClosedStabilizer

#print axioms topIntegralStabilizerPositiveCompact
#print axioms mem_topIntegralStabilizerPositiveCompact
#print axioms topStabilizer_isClosed
#print axioms topIntegralStabilizer_image

end Liu.Eq26TopOrbit
