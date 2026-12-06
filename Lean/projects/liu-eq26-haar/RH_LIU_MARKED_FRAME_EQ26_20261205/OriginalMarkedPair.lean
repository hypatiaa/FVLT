import GluedLocalFactors
import MarkedFrameNorm

/-! Liu's hyperbolic pair in the original exceptional glued plane (§10.2).
The source line is the one replaced by `x_k / bar(π) + z/N` in `gluedChart`.
The first block is retained in its original order. -/

namespace LiuGluedFactors

open Matrix Liu.Eq26TopFloor
open scoped Matrix

section Local

variable {ι K : Type*} [CommRing K] [StarRing K]

/-- From coefficients `(x,s,t)` in `(unchanged,u,v)` to coefficients in the
original glued basis. Here `u = -glued` and `v = z + N τ u`. -/
def markedChange (π : Kˣ) (τ : K) : Coordinates ι K ≃ₗ[K] Coordinates ι K where
  toFun a := (a.1, -a.2.1 - scale π * τ * a.2.2, a.2.2)
  invFun a := (a.1, -a.2.1 - scale π * τ * a.2.2, a.2.2)
  left_inv a := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change -(-a.2.1 - scale π * τ * a.2.2) - scale π * τ * a.2.2 = a.2.1
    ring
  right_inv a := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change -(-a.2.1 - scale π * τ * a.2.2) - scale π * τ * a.2.2 = a.2.1
    ring
  map_add' a b := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change -(a.2.1 + b.2.1) - scale π * τ * (a.2.2 + b.2.2) =
      (-a.2.1 - scale π * τ * a.2.2) + (-b.2.1 - scale π * τ * b.2.2)
    ring
  map_smul' c a := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change -(c * a.2.1) - scale π * τ * (c * a.2.2) =
      c * (-a.2.1 - scale π * τ * a.2.2)
    ring

@[simp] theorem markedChange_apply (π : Kˣ) (τ : K) (a : Coordinates ι K) :
    markedChange π τ a = (a.1, -a.2.1 - scale π * τ * a.2.2, a.2.2) := rfl

theorem markedChange_symm (π : Kˣ) (τ : K) :
    (markedChange π τ : Coordinates ι K ≃ₗ[K] Coordinates ι K).symm = markedChange π τ := by
  exact LinearEquiv.ext fun _ => rfl

/-- In the new frame the last two columns are an actual hyperbolic block.
The restriction to the unchanged orthogonal summand is exactly `other`. -/
theorem markedChange_pairing (other : (ι → K) → (ι → K) → K) (π : Kˣ) (τ : K)
    (hτ : τ + star τ = 1) (a b : Coordinates ι K) :
    gluedPairing other π (markedChange π τ a) (markedChange π τ b) =
      other a.1 b.1 + star a.2.1 * b.2.2 + star a.2.2 * b.2.1 := by
  have hNstar : star (scale π) = scale π := by simp [scale, star_mul]
  have hcoef : star (scale π * τ) + scale π * τ - scale π = 0 := by
    rw [star_mul, hNstar, mul_comm (star τ) (scale π), ← mul_add,
      add_comm (star τ), hτ, mul_one, sub_self]
  simp only [markedChange_apply, gluedPairing, star_sub, star_neg, star_mul, hNstar]
  calc
    _ = other a.1 b.1 + star a.2.1 * b.2.2 + star a.2.2 * b.2.1 +
        (star (scale π * τ) + scale π * τ - scale π) * star a.2.2 * b.2.2 := by
      rw [star_mul, hNstar]
      ring
    _ = _ := by rw [hcoef, zero_mul, zero_mul, add_zero]

/-- The same pairing identity in the original rational signature coordinates. -/
theorem markedRational_pairing (other : (ι → K) → (ι → K) → K) (π : Kˣ) (τ : K)
    (hτ : τ + star τ = 1) (a b : Coordinates ι K) :
    rationalPairing other π (gluedChart π (markedChange π τ a))
        (gluedChart π (markedChange π τ b)) =
      other a.1 b.1 + star a.2.1 * b.2.2 + star a.2.2 * b.2.1 := by
  rw [gluedChart_pairing, markedChange_pairing other π τ hτ]

/-- The two designated columns in the paper are the images of the two
coordinate unit vectors. The original marked `z` has coordinates `(-Nτ,1)`. -/
theorem markedPair_columns (π : Kˣ) (τ : K) :
    (markedChange π τ ((0 : ι → K), 1, 0) = (0, -1, 0)) ∧
    (markedChange π τ ((0 : ι → K), 0, 1) = (0, -(scale π * τ), 1)) ∧
    (markedChange π τ ((0 : ι → K), -(scale π * τ), 1) = (0, 0, 1)) := by
  simp

/-- In the rational signature basis the first marked hyperbolic column is
exactly the negative of the original exceptional glued column. -/
theorem markedPair_u_signature (π : Kˣ) (τ : K) :
    gluedChart π (markedChange π τ ((0 : ι → K), 1, 0)) =
      (0, -star (↑π⁻¹ : K), -invScale π) := by
  rw [(markedPair_columns (ι := ι) π τ).1, gluedChart_apply]
  simp

private theorem markedChange_integral (O : Subring K) (π : Kˣ) (τ : K)
    (hN : scale π ∈ O) (hτ : τ ∈ O) (a : Coordinates ι K)
    (ha : integralCoordinates O a) : integralCoordinates O (markedChange π τ a) :=
  ⟨ha.1, O.sub_mem (O.neg_mem ha.2.1) (O.mul_mem (O.mul_mem hN hτ) ha.2.2), ha.2.2⟩

/-- The change and its inverse preserve the original integral lattice.
No division by `N` or by two occurs in these glued coordinates. -/
theorem markedChange_integral_iff (O : Subring K) (π : Kˣ) (τ : K)
    (hN : scale π ∈ O) (hτ : τ ∈ O) (a : Coordinates ι K) :
    integralCoordinates O (markedChange π τ a) ↔ integralCoordinates O a := by
  constructor
  · intro ha
    have hh := markedChange_integral O π τ hN hτ (markedChange π τ a) ha
    exact (LinearEquiv.symm_apply_apply (markedChange π τ) a) ▸ hh
  · exact markedChange_integral O π τ hN hτ a

/-- Integral hyperbolic coordinates are exactly the paper's original
glued lattice, after composing with its rational signature chart. -/
theorem markedRational_integral_iff (O : Subring K) (π : Kˣ) (τ : K)
    (hN : scale π ∈ O) (hτ : τ ∈ O) (a : Coordinates ι K) :
    gluedChart π (markedChange π τ a) ∈ gluedLattice O π ↔ integralCoordinates O a := by
  constructor
  · rintro ⟨b, hb, he⟩
    exact (markedChange_integral_iff O π τ hN hτ a).mp ((gluedChart π).injective he ▸ hb)
  · intro ha
    exact ⟨markedChange π τ a, (markedChange_integral_iff O π τ hN hτ a).mpr ha, rfl⟩

/-- The two integral summands can be recovered by explicitly projecting
onto the marked hyperbolic plane and the unchanged orthogonal block. -/
theorem markedRational_integral_projection (O : Subring K) (π : Kˣ) (τ : K)
    (hN : scale π ∈ O) (hτ : τ ∈ O) (a : Coordinates ι K)
    (ha : gluedChart π (markedChange π τ a) ∈ gluedLattice O π) :
    gluedChart π (markedChange π τ (a.1, 0, 0)) ∈ gluedLattice O π ∧
    gluedChart π (markedChange π τ ((0 : ι → K), a.2.1, a.2.2)) ∈ gluedLattice O π := by
  have h := (markedRational_integral_iff O π τ hN hτ a).mp ha
  exact ⟨(markedRational_integral_iff O π τ hN hτ _).mpr ⟨h.1, O.zero_mem, O.zero_mem⟩,
    (markedRational_integral_iff O π τ hN hτ _).mpr ⟨fun _ => O.zero_mem, h.2⟩⟩

end Local

section Matrix

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Index the two marked columns by 0 and 1, followed by the unchanged block,
in the order used by the split and nonsplit matrix orbit charts. -/
def markedFinCoordinates : Coordinates (Fin n) K ≃ₗ[K] (Fin (n + 2) → K) where
  toFun a := Fin.cons a.2.1 (Fin.cons a.2.2 a.1)
  invFun a := (fun i => a i.succ.succ, a 0, a (Fin.succ 0))
  left_inv a := by
    simp [-Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  right_inv a := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [-Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  map_add' a b := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [-Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  map_smul' c a := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [-Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']

@[simp] theorem markedFinCoordinates_zero (a : Coordinates (Fin n) K) :
    markedFinCoordinates a 0 = a.2.1 := by simp [markedFinCoordinates]

@[simp] theorem markedFinCoordinates_one (a : Coordinates (Fin n) K) :
    markedFinCoordinates a (Fin.succ 0) = a.2.2 := by
  simp [markedFinCoordinates, -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']

@[simp] theorem markedFinCoordinates_succ_succ (a : Coordinates (Fin n) K) (i : Fin n) :
    markedFinCoordinates a i.succ.succ = a.1 i := by simp [markedFinCoordinates]

variable [StarRing K]

/-- The matrix used by the orbit construction represents the original glued
form, pulled back along the literal marked coordinate change. -/
theorem markedFrameGram_pairing (B : Matrix (Fin n) (Fin n) K) (π : Kˣ) (τ : K)
    (hτ : τ + star τ = 1) (a b : Coordinates (Fin n) K) :
    (star (markedFinCoordinates a)) ⬝ᵥ (markedFrameGram B *ᵥ markedFinCoordinates b) =
      gluedPairing (fun x y => (star x) ⬝ᵥ (B *ᵥ y)) π
        (markedChange π τ a) (markedChange π τ b) := by
  have h0 : (markedFrameGram B *ᵥ markedFinCoordinates b) 0 = b.2.2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, markedFrameGram,
      -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  have h1 : (markedFrameGram B *ᵥ markedFinCoordinates b) (Fin.succ 0) = b.2.1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, markedFrameGram,
      -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  have hm (i : Fin n) : (markedFrameGram B *ᵥ markedFinCoordinates b) i.succ.succ =
      (B *ᵥ b.1) i := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, markedFrameGram,
      -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  rw [markedChange_pairing _ π τ hτ]
  simp only [dotProduct, Fin.sum_univ_succ, Pi.star_apply, h0, h1, hm,
    markedFinCoordinates_zero, markedFinCoordinates_one, markedFinCoordinates_succ_succ]
  ring

omit [StarRing K] in
theorem markedFinCoordinates_integral_iff (O : Subring K) (a : Coordinates (Fin n) K) :
    (∀ i, markedFinCoordinates a i ∈ O) ↔ integralCoordinates O a := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.succ.succ, by simpa using h 0,
      by simpa [-Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one'] using h (Fin.succ 0)⟩
  · rintro ⟨hW, hs, ht⟩ i
    exact Fin.cases (by simpa using hs) (fun j => Fin.cases (by
      simpa [-Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one'] using ht)
      (fun k => by simpa using hW k) j) i

/-- The matrix basis integrality condition is exactly membership in Liu's
original glued lattice. -/
theorem markedFrame_integral_iff (O : Subring K) (π : Kˣ) (τ : K)
    (hN : scale π ∈ O) (hτ : τ ∈ O) (a : Coordinates (Fin n) K) :
    (∀ i, markedFinCoordinates a i ∈ O) ↔
      gluedChart π (markedChange π τ a) ∈ gluedLattice O π :=
  (markedFinCoordinates_integral_iff O a).trans (markedRational_integral_iff O π τ hN hτ a).symm

/-- Coordinates of the actual last vector in the frame used by the orbit. -/
def markedFrameLastVector (π : Kˣ) (τ : K) : Fin (n+2) → K :=
  markedFinCoordinates ((0 : Fin n → K), -(scale π * τ), 1)

theorem markedFrameLastVector_mem (B : Matrix (Fin n) (Fin n) K) (π : Kˣ) (τ : K)
    (hτ : τ + star τ = 1) (N : ℕ) (hN : scale π = (N : K)) :
    markedFrameLastVector π τ ∈ topNormFibre (markedFrameGram B) N := by
  change (star (markedFinCoordinates ((0 : Fin n → K), -(scale π * τ), 1))) ⬝ᵥ
    (markedFrameGram B *ᵥ markedFinCoordinates ((0 : Fin n → K), -(scale π * τ), 1)) = -(N : K)
  rw [markedFrameGram_pairing B π τ hτ, (markedPair_columns (ι := Fin n) π τ).2.2]
  simp [gluedPairing, hN]

omit [StarRing K] in
private theorem markedFrameGram_mul_eq_one {B C : Matrix (Fin n) (Fin n) K}
    (h : B * C = 1) : markedFrameGram B * markedFrameGram C = 1 := by
  have hEntry (i j : Fin n) : ∑ k, B i k * C k j = if i = j then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) j
  have hzero {m : ℕ} (i : Fin m) : (0 : Fin (m+1)) ≠ i.succ :=
    (Fin.succ_ne_zero i).symm
  ext i j
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i <;>
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun j'' => ?_) j') j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, markedFrameGram, Matrix.one_apply, hEntry,
      hzero, Fin.succ_ne_zero, -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']

omit [StarRing K] in
/-- The marked Gram is a matrix unit whenever the unchanged orthogonal
Gram is one. The inverse has the same hyperbolic block. -/
def markedFrameGramUnit (B : (Matrix (Fin n) (Fin n) K)ˣ) :
    (Matrix (Fin (n+2)) (Fin (n+2)) K)ˣ where
  val := markedFrameGram B.val
  inv := markedFrameGram B.inv
  val_inv := markedFrameGram_mul_eq_one B.val_inv
  inv_val := markedFrameGram_mul_eq_one B.inv_val

end Matrix

#print axioms markedRational_pairing
#print axioms markedPair_u_signature
#print axioms markedRational_integral_iff
#print axioms markedRational_integral_projection
#print axioms markedFrameGram_pairing
#print axioms markedFrame_integral_iff
#print axioms markedFrameLastVector_mem
#print axioms markedFrameGramUnit

end LiuGluedFactors
