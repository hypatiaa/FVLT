import GluedLocalFactors
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-! Factorization of the finite semilocal matrix model. Its scalar ring is the product over
conjugation orbits; a split orbit is one component endowed with its exchange involution. -/

open Set Topology
open scoped Matrix

namespace LiuGluedFactors

section MatrixUnits

variable {ι τ : Type*} {F : τ → Type*} [Fintype ι] [DecidableEq ι]
  [∀ t, CommRing (F t)] [∀ t, StarRing (F t)] [∀ t, TopologicalSpace (F t)]

def matrixFactors : Matrix ι ι (∀ t, F t) ≃ₜ* (∀ t, Matrix ι ι (F t)) where
  __ := Matrix.piRingEquiv.toMulEquiv
  continuous_toFun := continuous_pi fun t => continuous_matrix fun i j =>
    (continuous_apply t).comp (continuous_id.matrix_elem i j)
  continuous_invFun := continuous_matrix fun i j => continuous_pi fun t =>
    (continuous_apply t).matrix_elem i j

def matrixUnitFactors : (Matrix ι ι (∀ t, F t))ˣ ≃ₜ* (∀ t, (Matrix ι ι (F t))ˣ) :=
  (Units.mapContinuousMulEquiv matrixFactors).trans ContinuousMulEquiv.piUnits

omit [∀ t, StarRing (F t)] in
@[simp] theorem matrixUnitFactors_val (u : (Matrix ι ι (∀ t, F t))ˣ) (t : τ) (i j : ι) :
    (↑(matrixUnitFactors u t) : Matrix ι ι (F t)) i j = (↑u : Matrix ι ι (∀ t, F t)) i j t := rfl

omit [∀ t, StarRing (F t)] in
@[simp] theorem matrixUnitFactors_inv_val (u : (Matrix ι ι (∀ t, F t))ˣ) (t : τ) (i j : ι) :
    (↑(matrixUnitFactors u t)⁻¹ : Matrix ι ι (F t)) i j = (↑u⁻¹ : Matrix ι ι (∀ t, F t)) i j t := rfl

abbrev modelMark {σ : Type*} (z : σ → ι → ∀ t, F t) (t : τ) (s : σ) (i : ι) : F t := z s i t

section MarkedLevel

variable {S σ : Type*} [CommRing S] [StarRing S]

/-- Gram isometries fixing each marked vector. Use an empty family for the full middle unitary
group, and the singleton `z` for its terminal stabilizer. -/
def markedGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι S) (z : σ → ι → S) (u : (Matrix ι ι S)ˣ) : Prop :=
  (↑u : Matrix ι ι S)ᴴ * J * (↑u : Matrix ι ι S) = J ∧ ∀ s, (↑u : Matrix ι ι S) *ᵥ z s = z s

/-- Integral preservation in both directions in the chosen glued lattice basis. -/
def integralMatrixUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Subring S)
    (u : (Matrix ι ι S)ˣ) : Prop :=
  (∀ i j, (↑u : Matrix ι ι S) i j ∈ O) ∧ ∀ i j, (↑u⁻¹ : Matrix ι ι S) i j ∈ O

omit [StarRing S] in
theorem integralMatrix_iff_maps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Subring S) (A : Matrix ι ι S) :
    (∀ i j, A i j ∈ O) ↔ ∀ x : ι → S, (∀ i, x i ∈ O) → ∀ i, (A *ᵥ x) i ∈ O := by
  constructor
  · intro h x hx i
    apply O.sum_mem
    intro j _
    exact O.mul_mem (h i j) (hx j)
  · intro h i j
    let x : ι → S := fun k => if k = j then 1 else 0
    have hx (k : ι) : x k ∈ O := by by_cases hk : k = j <;> simp [x, hk]
    have eq : (A *ᵥ x) i = A i j := by
      simp [Matrix.mulVec, dotProduct, x, Finset.sum_ite_eq']
    exact eq ▸ h x hx i

/-- Principal-level congruence read in the marked glued coordinates. -/
def principalMatrixLevel {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Ideal S)
    (u : (Matrix ι ι S)ˣ) : Prop := ∀ i j, ((↑u : Matrix ι ι S) - 1) i j ∈ d

end MarkedLevel

theorem markedGram_factors_iff {σ : Type*} (J : Matrix ι ι (∀ t, F t))
    (z : σ → ι → ∀ t, F t) (u : (Matrix ι ι (∀ t, F t))ˣ) :
    markedGram J z u ↔ ∀ t, markedGram ((matrixFactors J) t) (modelMark z t) (matrixUnitFactors u t) := by
  constructor
  · rintro ⟨hG, hz⟩ t
    refine ⟨?_, ?_⟩
    · ext i j
      have hh := congrFun (congrFun (congrFun hG i) j) t
      simpa [matrixFactors, Matrix.mul_apply, Matrix.conjTranspose_apply] using hh
    · intro s
      ext i
      have hh := congrFun (congrFun (hz s) i) t
      simpa [Matrix.mulVec, dotProduct] using hh
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j t
      have hh := congrFun (congrFun (h t).1 i) j
      simpa [matrixFactors, Matrix.mul_apply, Matrix.conjTranspose_apply] using hh
    · intro s
      ext i t
      have hh := congrFun ((h t).2 s) i
      simpa [Matrix.mulVec, dotProduct] using hh

omit [∀ t, StarRing (F t)] in
theorem integralMatrixUnit_factors_iff (O : ∀ t, Subring (F t)) (u : (Matrix ι ι (∀ t, F t))ˣ) :
    integralMatrixUnit (productSubring O) u ↔ ∀ t, integralMatrixUnit (O t) (matrixUnitFactors u t) := by
  constructor
  · exact fun ⟨h, h'⟩ t => ⟨fun i j => h i j t, fun i j => h' i j t⟩
  · exact fun h => ⟨fun i j t => (h t).1 i j, fun i j t => (h t).2 i j⟩

omit [∀ t, StarRing (F t)] in
/-- The last-vector orbit map is `u ↦ u⁻¹z` in each local model, with no coordinate phase or
change of the target vector introduced by the factorization. -/
theorem inverseOrbit_factors (u : (Matrix ι ι (∀ t, F t))ˣ)
    (z : ι → ∀ t, F t) (t : τ) (i : ι) :
    (((↑u⁻¹ : Matrix ι ι (∀ t, F t)) *ᵥ z) i) t =
      ((↑(matrixUnitFactors u t)⁻¹ : Matrix ι ι (F t)) *ᵥ fun j => z j t) i := by
  simp [Matrix.mulVec, dotProduct]

def productIdeal (d : ∀ t, Ideal (F t)) : Ideal (∀ t, F t) := Ideal.pi d

omit [∀ t, StarRing (F t)] in
theorem principalMatrixLevel_factors_iff (d : ∀ t, Ideal (F t)) (u : (Matrix ι ι (∀ t, F t))ˣ) :
    principalMatrixLevel (productIdeal d) u ↔ ∀ t, principalMatrixLevel (d t) (matrixUnitFactors u t) := by
  classical
  simp only [principalMatrixLevel, productIdeal, Ideal.mem_pi,
    Matrix.sub_apply, Pi.sub_apply, matrixUnitFactors_val, Matrix.one_apply]
  constructor
  · intro h t i j
    by_cases eq : i = j <;> simpa [eq] using h i j t
  · intro h i j t
    by_cases eq : i = j <;> simpa [eq] using h t i j

section IntegralLevel

variable {S : Type*} [CommRing S]

def idealImage (O : Subring S) (d : Ideal O) : Set S :=
  Subtype.val '' (d : Set O)

def principalIntegralLevel (O : Subring S) (d : Ideal O) (u : (Matrix ι ι S)ˣ) : Prop :=
  ∀ i j, ((↑u : Matrix ι ι S) - 1) i j ∈ idealImage O d

end IntegralLevel

def productIntegralRingEquiv (O : ∀ t, Subring (F t)) : productSubring O ≃+* (∀ t, O t) where
  toFun x t := ⟨x.val t, x.property t⟩
  invFun x := ⟨fun t => (x t).val, fun t => (x t).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def productIntegralIdeal (O : ∀ t, Subring (F t)) (d : ∀ t, Ideal (O t)) : Ideal (productSubring O) :=
  (Ideal.pi d).comap (productIntegralRingEquiv O).toRingHom

omit [∀ t, StarRing (F t)] [∀ t, TopologicalSpace (F t)] in
theorem mem_idealImage_factors_iff (O : ∀ t, Subring (F t)) (d : ∀ t, Ideal (O t))
    (x : ∀ t, F t) :
    x ∈ idealImage (productSubring O) (productIntegralIdeal O d) ↔
      ∀ t, x t ∈ idealImage (O t) (d t) := by
  classical
  constructor
  · rintro ⟨a, ha, rfl⟩ t
    change productIntegralRingEquiv O a ∈ Ideal.pi d at ha
    exact ⟨⟨a.val t, a.property t⟩, (Ideal.mem_pi _ _).mp ha t, rfl⟩
  · intro h
    choose a hd he using h
    let aa : productSubring O := ⟨fun t => (a t).val, fun t => (a t).property⟩
    refine ⟨aa, ?_, funext he⟩
    change productIntegralRingEquiv O aa ∈ Ideal.pi d
    exact (Ideal.mem_pi _ _).mpr hd

omit [∀ t, StarRing (F t)] in
theorem principalIntegralLevel_factors_iff (O : ∀ t, Subring (F t)) (d : ∀ t, Ideal (O t))
    (u : (Matrix ι ι (∀ t, F t))ˣ) :
    principalIntegralLevel (productSubring O) (productIntegralIdeal O d) u ↔
      ∀ t, principalIntegralLevel (O t) (d t) (matrixUnitFactors u t) := by
  classical
  simp only [principalIntegralLevel, mem_idealImage_factors_iff, Matrix.sub_apply, Pi.sub_apply,
    matrixUnitFactors_val, Matrix.one_apply]
  constructor
  · intro h t i j
    by_cases eq : i = j <;> simpa [eq] using h i j t
  · intro h i j t
    by_cases eq : i = j <;> simpa [eq] using h t i j

private def componentSubtypeHomeo {X : τ → Type*} [∀ t, TopologicalSpace (X t)]
    (q : ∀ t, X t → Prop) : {u : ∀ t, X t // ∀ t, q t (u t)} ≃ₜ (∀ t, {x // q t x}) where
  toEquiv := Equiv.subtypePiEquivPi
  continuous_toFun := continuous_pi fun t =>
    ((continuous_apply t).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun t => continuous_subtype_val.comp (continuous_apply t)).subtype_mk _

omit [∀ t, StarRing (F t)] in
private def matrixUnitFactorsRestrict (p : (Matrix ι ι (∀ t, F t))ˣ → Prop)
    (q : ∀ t, (Matrix ι ι (F t))ˣ → Prop) (hp : ∀ u, p u ↔ ∀ t, q t (matrixUnitFactors u t)) :
    {u // p u} ≃ₜ (∀ t, {u // q t u}) :=
  (matrixUnitFactors.toHomeomorph.subtype hp).trans (componentSubtypeHomeo q)

/-- The matrix factorization restricts to a homeomorphism of the marked Gram isometries. -/
def markedGramFactors {σ : Type*} (J : Matrix ι ι (∀ t, F t)) (z : σ → ι → ∀ t, F t) :
    {u // markedGram J z u} ≃ₜ (∀ t, {u // markedGram ((matrixFactors J) t) (modelMark z t) u}) :=
  matrixUnitFactorsRestrict _ _ (markedGram_factors_iff J z)

/-- The marked integral group at principal level is also the product of the actual local tests.
The congruence ideals live in the local integer subrings, not in the ambient fields. -/
def markedIntegralLevelFactors {σ : Type*} (J : Matrix ι ι (∀ t, F t)) (z : σ → ι → ∀ t, F t)
    (O : ∀ t, Subring (F t)) (d : ∀ t, Ideal (O t)) :
    {u // markedGram J z u ∧ integralMatrixUnit (productSubring O) u ∧
      principalIntegralLevel (productSubring O) (productIntegralIdeal O d) u} ≃ₜ
    (∀ t, {u // markedGram ((matrixFactors J) t) (modelMark z t) u ∧
      integralMatrixUnit (O t) u ∧ principalIntegralLevel (O t) (d t) u}) := by
  apply matrixUnitFactorsRestrict
  intro u
  rw [markedGram_factors_iff, integralMatrixUnit_factors_iff, principalIntegralLevel_factors_iff]
  exact ⟨fun ⟨h, h', h''⟩ t => ⟨h t, h' t, h'' t⟩,
    fun h => ⟨fun t => (h t).1, fun t => (h t).2.1, fun t => (h t).2.2⟩⟩

#print axioms markedGramFactors
#print axioms markedIntegralLevelFactors
#print axioms inverseOrbit_factors
#print axioms integralMatrixUnit_factors_iff
#print axioms principalMatrixLevel_factors_iff

end MatrixUnits

end LiuGluedFactors
