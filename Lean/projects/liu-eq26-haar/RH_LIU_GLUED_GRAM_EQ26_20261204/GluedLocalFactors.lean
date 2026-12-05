import Mathlib

/-! The marked middle lattice and its product over finite conjugation orbits.
The first block contains every unchanged basis vector, including any Witt pairs.
The other two coordinates are the distinguished source column and `z`. -/

namespace LiuGluedFactors

abbrev Coordinates (ι K : Type*) := (ι → K) × K × K

section Local

variable {ι K : Type*} [CommRing K] [StarRing K]

def scale (π : Kˣ) : K := (π : K) * star (π : K)

def invScale (π : Kˣ) : K := (↑π⁻¹ : K) * star (↑π⁻¹ : K)

theorem scale_mul_invScale (π : Kˣ) : scale π * invScale π = 1 := by
  have h : (π : K) * (↑π⁻¹ : K) = 1 := π.mul_inv
  have hs : star (↑π⁻¹ : K) * star (π : K) = 1 := by
    simpa only [star_mul, star_one] using congrArg star h
  calc
    _ = ((π : K) * (↑π⁻¹ : K)) * (star (↑π⁻¹ : K) * star (π : K)) := by
      unfold scale invScale
      ring
    _ = 1 := by rw [h, hs, one_mul]

/-- Coordinates in the glued basis map to rational coordinates by replacing
the marked source vector with `x_k/bar(π) + z/N` and retaining `z`. -/
def gluedChart (π : Kˣ) : Coordinates ι K ≃ Coordinates ι K where
  toFun a := (a.1, star (↑π⁻¹ : K) * a.2.1, invScale π * a.2.1 + a.2.2)
  invFun x := (x.1, star (π : K) * x.2.1, x.2.2 - (↑π⁻¹ : K) * x.2.1)
  left_inv a := by
    have hs : star (π : K) * star (↑π⁻¹ : K) = 1 := by
      simpa only [star_mul, star_one] using congrArg star π.inv_mul
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change star (π : K) * (star (↑π⁻¹ : K) * a.2.1) = a.2.1
        rw [← mul_assoc, hs, one_mul]
      · change invScale π * a.2.1 + a.2.2 - (↑π⁻¹ : K) *
          (star (↑π⁻¹ : K) * a.2.1) = a.2.2
        unfold invScale
        ring
  right_inv x := by
    have hs : star (↑π⁻¹ : K) * star (π : K) = 1 := by
      simpa only [star_mul, star_one] using congrArg star π.mul_inv
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change star (↑π⁻¹ : K) * (star (π : K) * x.2.1) = x.2.1
        rw [← mul_assoc, hs, one_mul]
      · change invScale π * (star (π : K) * x.2.1) +
          (x.2.2 - (↑π⁻¹ : K) * x.2.1) = x.2.2
        unfold invScale
        rw [mul_assoc, ← mul_assoc (star (↑π⁻¹ : K)), hs, one_mul]
        ring

@[simp] theorem gluedChart_apply (π : Kˣ) (a : Coordinates ι K) :
    gluedChart π a = (a.1, star (↑π⁻¹ : K) * a.2.1, invScale π * a.2.1 + a.2.2) := rfl

@[simp] theorem gluedChart_symm_apply (π : Kˣ) (x : Coordinates ι K) :
    (gluedChart π).symm x = (x.1, star (π : K) * x.2.1, x.2.2 - (↑π⁻¹ : K) * x.2.1) := rfl

theorem marked_vector_coordinates (π : Kˣ) (x : ι → K) (xk t : K) :
    (gluedChart π).symm (x, xk, -(invScale π * t)) =
      (x, star (π : K) * xk, -(invScale π * t) - (↑π⁻¹ : K) * xk) := rfl

def integralCoordinates (O : Subring K) (a : Coordinates ι K) : Prop :=
  (∀ i, a.1 i ∈ O) ∧ a.2.1 ∈ O ∧ a.2.2 ∈ O

/-- The lattice is the image of integral coefficients in the glued basis. -/
def gluedLattice (O : Subring K) (π : Kˣ) : Set (Coordinates ι K) :=
  gluedChart π '' {a | integralCoordinates O a}

theorem mem_gluedLattice_iff (O : Subring K) (π : Kˣ) (x : Coordinates ι K) :
    x ∈ gluedLattice O π ↔
      (∀ i, x.1 i ∈ O) ∧ star (π : K) * x.2.1 ∈ O ∧ x.2.2 - (↑π⁻¹ : K) * x.2.1 ∈ O := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    change integralCoordinates O ((gluedChart π).symm (gluedChart π a))
    rwa [Equiv.symm_apply_apply]
  · intro hx
    exact ⟨(gluedChart π).symm x, hx, Equiv.apply_symm_apply (gluedChart π) x⟩

/-- The source intersection is the marked lattice with its distinguished
coordinate in `π O`, as in §13.2. Only `N` must be integral for this form. -/
theorem source_intersection_iff (O : Subring K) (π : Kˣ) (hN : scale π ∈ O)
    (x : ι → K) (xk : K) :
    (x, xk, 0) ∈ gluedLattice O π ↔
      (∀ i, x i ∈ O) ∧ ∃ a ∈ O, xk = (π : K) * a := by
  rw [mem_gluedLattice_iff]
  change ((∀ i, x i ∈ O) ∧ star (π : K) * xk ∈ O ∧ 0 - (↑π⁻¹ : K) * xk ∈ O) ↔ _
  rw [zero_sub]
  constructor
  · rintro ⟨hx, _, ha⟩
    refine ⟨hx, (↑π⁻¹ : K) * xk, by simpa only [neg_neg] using O.neg_mem ha, ?_⟩
    rw [← mul_assoc, π.mul_inv, one_mul]
  · rintro ⟨hx, a, ha, rfl⟩
    refine ⟨hx, ?_, ?_⟩
    · rw [← mul_assoc, mul_comm (star (π : K))]
      exact O.mul_mem hN ha
    · rw [← mul_assoc, π.inv_mul, one_mul]
      exact O.neg_mem ha

/-- An arbitrary unchanged Witt pairing, together with the orthogonal marked
source line of norm one and `z` of norm `-N`. -/
def rationalPairing (other : (ι → K) → (ι → K) → K) (π : Kˣ)
    (x y : Coordinates ι K) : K :=
  other x.1 y.1 + star x.2.1 * y.2.1 - scale π * star x.2.2 * y.2.2

/-- The marked Gram block in the glued basis has rows `(0,-1)` and `(-1,-N)`. -/
def gluedPairing (other : (ι → K) → (ι → K) → K) (π : Kˣ)
    (a b : Coordinates ι K) : K :=
  other a.1 b.1 - star a.2.1 * b.2.2 - star a.2.2 * b.2.1 - scale π * star a.2.2 * b.2.2

theorem gluedChart_pairing (other : (ι → K) → (ι → K) → K) (π : Kˣ)
    (a b : Coordinates ι K) :
    rationalPairing other π (gluedChart π a) (gluedChart π b) = gluedPairing other π a b := by
  have hr : star (invScale π) = invScale π := by
    simp [invScale, star_mul]
  have hmarked : star (star (↑π⁻¹ : K) * a.2.1) * (star (↑π⁻¹ : K) * b.2.1) =
      invScale π * star a.2.1 * b.2.1 := by
    simp only [star_mul, star_star, invScale]
    ring
  simp only [rationalPairing, gluedChart_apply, gluedPairing, hmarked]
  simp only [star_add, star_mul, hr]
  calc
    _ = other a.1 b.1 + (invScale π - scale π * invScale π * invScale π) *
          star a.2.1 * b.2.1 - (scale π * invScale π) * star a.2.1 * b.2.2 -
          (scale π * invScale π) * star a.2.2 * b.2.1 - scale π * star a.2.2 * b.2.2 := by ring
    _ = _ := by rw [scale_mul_invScale]; ring

end Local

section Product

variable {ι V : Type*} {K : V → Type*} [∀ v, CommRing (K v)] [∀ v, StarRing (K v)]

def productUnit (π : ∀ v, (K v)ˣ) : (∀ v, K v)ˣ where
  val v := π v
  inv v := ↑(π v)⁻¹
  val_inv := funext fun v => (π v).mul_inv
  inv_val := funext fun v => (π v).inv_mul

def productSubring (O : ∀ v, Subring (K v)) : Subring (∀ v, K v) where
  carrier := {x | ∀ v, x v ∈ O v}
  mul_mem' ha hb v := (O v).mul_mem (ha v) (hb v)
  one_mem' v := (O v).one_mem
  add_mem' ha hb v := (O v).add_mem (ha v) (hb v)
  zero_mem' v := (O v).zero_mem
  neg_mem' ha v := (O v).neg_mem (ha v)

/-- Move between semilocal vector coordinates and the family over conjugation
orbits. A split pair is one factor, with its exchange involution. -/
def productCoordinates : Coordinates ι (∀ v, K v) ≃ (∀ v, Coordinates ι (K v)) where
  toFun x v := (fun i => x.1 i v, x.2.1 v, x.2.2 v)
  invFun y := (fun i v => (y v).1 i, fun v => (y v).2.1, fun v => (y v).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regrouping followed by the actual inverse glued chart in each factor. -/
def productChart (π : ∀ v, (K v)ˣ) :
    Coordinates ι (∀ v, K v) ≃ (∀ v, Coordinates ι (K v)) :=
  productCoordinates.trans (Equiv.piCongrRight fun v => (gluedChart (π v)).symm)

@[simp] theorem productChart_apply (π : ∀ v, (K v)ˣ) (x : Coordinates ι (∀ v, K v)) (v : V) :
    productChart π x v = (gluedChart (π v)).symm (productCoordinates x v) := rfl

/-- Integral semilocal lattice membership is precisely local glued-basis
coefficient membership, separately at each conjugation orbit. -/
theorem product_mem_iff (π : ∀ v, (K v)ˣ) (O : ∀ v, Subring (K v))
    (x : Coordinates ι (∀ v, K v)) :
    (∀ v, productCoordinates x v ∈ gluedLattice (O v) (π v)) ↔
      ∀ v, integralCoordinates (O v) (productChart π x v) := by
  simp only [productChart_apply, mem_gluedLattice_iff, integralCoordinates, gluedChart_symm_apply]

/-- Applying the glued basis over the semilocal product ring gives exactly
the same lattice as applying the chosen glued basis separately at every orbit. -/
theorem semilocal_mem_iff (π : ∀ v, (K v)ˣ) (O : ∀ v, Subring (K v))
    (x : Coordinates ι (∀ v, K v)) :
    x ∈ gluedLattice (productSubring O) (productUnit π) ↔
      ∀ v, productCoordinates x v ∈ gluedLattice (O v) (π v) := by
  simp only [mem_gluedLattice_iff]
  change ((∀ i v, x.1 i v ∈ O v) ∧ (∀ v, star (π v : K v) * x.2.1 v ∈ O v) ∧
    (∀ v, x.2.2 v - (↑(π v)⁻¹ : K v) * x.2.1 v ∈ O v)) ↔
      ∀ v, (∀ i, x.1 i v ∈ O v) ∧ star (π v : K v) * x.2.1 v ∈ O v ∧
        x.2.2 v - (↑(π v)⁻¹ : K v) * x.2.1 v ∈ O v
  constructor
  · exact fun ⟨hW, hk, hz⟩ v => ⟨fun i => hW i v, hk v, hz v⟩
  · exact fun h => ⟨fun i v => (h v).1 i, fun v => (h v).2.1, fun v => (h v).2.2⟩

/-- The integral semilocal marked lattice identifies with the product of
the local integral coefficient modules, in their original glued bases. -/
def integralProductEquiv (π : ∀ v, (K v)ˣ) (O : ∀ v, Subring (K v)) :
    {x : Coordinates ι (∀ v, K v) // x ∈ gluedLattice (productSubring O) (productUnit π)} ≃
      (∀ v, {a : Coordinates ι (K v) // integralCoordinates (O v) a}) where
  toFun x v := ⟨productChart π x.val v,
    ((semilocal_mem_iff π O x.val).trans (product_mem_iff π O x.val)).mp x.property v⟩
  invFun a := ⟨(productChart π).symm fun v => (a v).val,
    ((semilocal_mem_iff π O _).trans (product_mem_iff π O _)).mpr (by
      simp only [Equiv.apply_symm_apply]
      exact fun v => (a v).property)⟩
  left_inv x := by
    apply Subtype.ext
    exact Equiv.symm_apply_apply (productChart π) x.val
  right_inv a := by
    funext v
    apply Subtype.ext
    exact congrFun (Equiv.apply_symm_apply (productChart π) (fun w => (a w).val)) v

theorem productChart_preserves_pairing (π : ∀ v, (K v)ˣ)
    (other : ∀ v, (ι → K v) → (ι → K v) → K v) (x y : Coordinates ι (∀ v, K v)) :
    (fun v => rationalPairing (other v) (π v) (productCoordinates x v) (productCoordinates y v)) =
      (fun v => gluedPairing (other v) (π v) (productChart π x v) (productChart π y v)) := by
  funext v
  simp only [productChart_apply]
  rw [← gluedChart_pairing, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Product

end LiuGluedFactors
