import OrbitalBlockModel
import OrbitalTriangularRecovery

/-! Continuous recovery of `(l,y)` from the compact integral matrix pair in Liu §10.4. -/

open Set Topology LiuOrbitalStep
open scoped Matrix

namespace LiuOrbitalSupport

structure WittUpper (R : Type*) (n m : ℕ) where
  A : Matrix (Fin n) (Fin n) R
  B : Matrix (Fin n) (Fin m) R
  C : Matrix (Fin n) (Fin n) R
  D : Matrix (Fin m) (Fin n) R
  E : Matrix (Fin n) (Fin n) R

variable {R : Type*} {n m : ℕ} [CommRing R] [StarRing R]

def WittUpper.matrix (u : WittUpper R n m) : WittMatrix R n m :=
  upperWitt u.A u.C u.E u.B u.D

abbrev Square (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R
abbrev headDiagonal (p : Fin n → Rˣ) : Square R n := Matrix.diagonal fun j => (p j : R)
abbrev headDiagonalInv (p : Fin n → Rˣ) : Square R n := Matrix.diagonal fun j => (↑(p j)⁻¹ : R)

omit [StarRing R] in
private theorem headDiagonal_mul_inv (p : Fin n → Rˣ) :
    headDiagonal p * headDiagonalInv p = 1 := by
  unfold headDiagonal headDiagonalInv
  rw [Matrix.diagonal_mul_diagonal]
  simp

omit [StarRing R] in
private theorem headDiagonal_inv_mul (p : Fin n → Rˣ) :
    headDiagonalInv p * headDiagonal p = 1 := by
  unfold headDiagonal headDiagonalInv
  rw [Matrix.diagonal_mul_diagonal]
  simp

omit [StarRing R] in
private theorem lowerLeftEntry_eq_mul (E A : Square R n) (p : Fin n → Rˣ) :
    lowerLeftEntry E A (fun j => (p j : R)) = E * headDiagonal p * A := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [lowerLeftEntry, headDiagonal, Matrix.mul_diagonal]

omit [StarRing R] in
private theorem det_lower_one {E : Square R n} (h : LowerUnitriangular E) : Matrix.det E = 1 := by
  rw [Matrix.det_of_isLowerTriangular E (fun _ _ hij => h.2 _ _ hij)]
  simp [h.1]

omit [StarRing R] in
private theorem det_upper_one {A : Square R n} (h : UpperUnitriangular A) : Matrix.det A = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := A) (fun _ _ hij => h.2 _ _ hij)]
  simp [h.1]

omit [StarRing R] in
private theorem adjugate_left {N : Square R n} (hN : Matrix.det N = 1) : N.adjugate * N = 1 := by
  rw [Matrix.adjugate_mul, hN, one_smul]

omit [StarRing R] in
private theorem adjugate_right {N : Square R n} (hN : Matrix.det N = 1) : N * N.adjugate = 1 := by
  rw [Matrix.mul_adjugate, hN, one_smul]

private def recoverPair (p : Fin n → Rˣ) (J Jinv : Matrix (Fin m) (Fin m) R)
    (rE rA : Square R n → Square R n) (M k₁ : WittMatrix R n m) :
    WittMatrix R n m × WittMatrix R n m :=
  let E₁ := rE (B31 M)
  let A₂ := rA (B31 M)
  let D₁ := B21 M * A₂.adjugate * headDiagonalInv p
  let B₂ := headDiagonalInv p * E₁.adjugate * B32 M
  let L := B22 M - D₁ * headDiagonal p * B₂
  let C₁ := B11 M * A₂.adjugate * headDiagonalInv p
  let A₁ := E₁ᴴ.adjugate
  let B₁ := -(A₁ * D₁ᴴ * J)
  (middleOnly (Jinv * Lᴴ * J), wittAdjoint J Jinv (upperWitt A₁ C₁ E₁ B₁ D₁) * k₁)

private theorem recoverPair_eq (p : Fin n → Rˣ) (J Jinv : Matrix (Fin m) (Fin m) R)
    (Q : Square R n) (rE rA : Square R n → Square R n)
    (u₁ u₂ : WittUpper R n m) (L : Matrix (Fin m) (Fin m) R) (M k₁ : WittMatrix R n m)
    (he : LowerUnitriangular u₁.E) (ha : UpperUnitriangular u₂.A)
    (hue : u₁.matrixᴴ * wittGram J * u₁.matrix = wittGram J)
    (hM : M = u₁.matrix * headMiddle (headDiagonal p) Q L * u₂.matrix)
    (hrec : ∀ E A, LowerUnitriangular E → UpperUnitriangular A →
      rE (lowerLeftEntry E A (fun j => (p j : R))) = E ∧
      rA (lowerLeftEntry E A (fun j => (p j : R))) = A) :
    recoverPair p J Jinv rE rA M k₁ =
      (middleOnly (Jinv * Lᴴ * J), wittAdjoint J Jinv u₁.matrix * k₁) := by
  obtain ⟨h31, h32, h21, h22, h11, -⟩ := orbital_block_entries u₁.A u₁.C u₁.E u₂.A u₂.C u₂.E
    (headDiagonal p) Q u₁.B u₂.B u₁.D u₂.D L M hM
  have hentry : B31 M = lowerLeftEntry u₁.E u₂.A (fun j => (p j : R)) :=
    h31.trans (lowerLeftEntry_eq_mul _ _ _).symm
  obtain ⟨hE, hA⟩ := hrec _ _ he ha
  have hE' : rE (B31 M) = u₁.E := by rw [hentry, hE]
  have hA' : rA (B31 M) = u₂.A := by rw [hentry, hA]
  have hright : ∀ T : Matrix (Fin m) (Fin n) R,
      T * headDiagonal p * u₂.A * u₂.A.adjugate * headDiagonalInv p = T := by
    intro T
    simp only [Matrix.mul_assoc, adjugate_right (det_upper_one ha), Matrix.mul_one,
      headDiagonal_mul_inv p]
  have hD : B21 M * u₂.A.adjugate * headDiagonalInv p = u₁.D := by
    rw [h21, hright]
  have hC : B11 M * u₂.A.adjugate * headDiagonalInv p = u₁.C := by
    rw [h11]
    simp only [Matrix.mul_assoc, adjugate_right (det_upper_one ha), Matrix.mul_one, headDiagonal_mul_inv p]
  have hB₂ : headDiagonalInv p * u₁.E.adjugate * B32 M = u₂.B := by
    rw [h32]
    calc
      headDiagonalInv p * u₁.E.adjugate * (u₁.E * headDiagonal p * u₂.B) =
        (headDiagonalInv p * ((u₁.E.adjugate * u₁.E) * headDiagonal p)) * u₂.B := by
          simp only [Matrix.mul_assoc]
      _ = u₂.B := by rw [adjugate_left (det_lower_one he), Matrix.one_mul,
        headDiagonal_inv_mul p, Matrix.one_mul]
  have hL : B22 M - u₁.D * headDiagonal p * u₂.B = L := by rw [h22, add_sub_cancel_right]
  have hdet : Matrix.det u₁.Eᴴ = 1 := by rw [Matrix.det_conjTranspose, det_lower_one he, star_one]
  obtain ⟨hGA, hGB⟩ := upperWitt_gram_entries u₁.A u₁.C u₁.E u₁.B u₁.D J hue
  have hA₁ : u₁.Eᴴ.adjugate = u₁.A := by
    calc
      u₁.Eᴴ.adjugate = u₁.Eᴴ.adjugate * (u₁.Eᴴ * u₁.A) := by rw [hGA, mul_one]
      _ = u₁.A := by rw [← mul_assoc, adjugate_left hdet, one_mul]
  have hB₁ : -(u₁.A * u₁.Dᴴ * J) = u₁.B := by
    have hGB' : u₁.Eᴴ * u₁.B = -(u₁.Dᴴ * J) := eq_neg_of_add_eq_zero_left hGB
    calc
      -(u₁.A * u₁.Dᴴ * J) = u₁.A * (u₁.Eᴴ * u₁.B) := by
        rw [hGB', Matrix.mul_neg, Matrix.mul_assoc]
      _ = u₁.B := by rw [← hA₁, ← Matrix.mul_assoc, adjugate_left hdet, Matrix.one_mul]
  simp only [recoverPair, hE', hA', hD, hB₂, hL, hC, hA₁, hB₁, WittUpper.matrix]

variable [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]

private theorem continuous_recoverPair (p : Fin n → Rˣ) (J Jinv : Matrix (Fin m) (Fin m) R)
    (rE rA : Square R n → Square R n) (he : Continuous rE) (ha : Continuous rA) :
    Continuous (fun q : WittMatrix R n m × WittMatrix R n m =>
      recoverPair p J Jinv rE rA q.1 q.2) := by
  have hb (f : Fin n → WittIndex n m) (g : Fin n → WittIndex n m) :
      Continuous (fun M : WittMatrix R n m => M.submatrix f g) :=
    continuous_id.matrix_submatrix f g
  have hb31 : Continuous (fun q : WittMatrix R n m × WittMatrix R n m => B31 q.1) :=
    (hb _ _).comp continuous_fst
  have hE := he.comp hb31
  have hA := ha.comp hb31
  have h21 : Continuous (fun q : WittMatrix R n m × WittMatrix R n m => B21 q.1) :=
    continuous_fst.matrix_submatrix _ _
  have h22 : Continuous (fun q : WittMatrix R n m × WittMatrix R n m => B22 q.1) :=
    continuous_fst.matrix_submatrix _ _
  have h32 : Continuous (fun q : WittMatrix R n m × WittMatrix R n m => B32 q.1) :=
    continuous_fst.matrix_submatrix _ _
  have h11 : Continuous (fun q : WittMatrix R n m × WittMatrix R n m => B11 q.1) :=
    continuous_fst.matrix_submatrix _ _
  have hD := (h21.matrix_mul hA.matrix_adjugate).matrix_mul (continuous_const (y := headDiagonalInv p))
  have hB := ((continuous_const (y := headDiagonalInv p)).matrix_mul hE.matrix_adjugate).matrix_mul h32
  have hL := h22.sub ((hD.matrix_mul (continuous_const (y := headDiagonal p))).matrix_mul hB)
  have hC := (h11.matrix_mul hA.matrix_adjugate).matrix_mul (continuous_const (y := headDiagonalInv p))
  have hleft := hE.matrix_conjTranspose.matrix_adjugate
  have hright := ((hleft.matrix_mul hD.matrix_conjTranspose).matrix_mul (continuous_const (y := J))).neg
  have hl : Continuous (fun q : WittMatrix R n m × WittMatrix R n m => (middleOnly (Jinv * (B22 q.1 -
      (B21 q.1 * (rA (B31 q.1)).adjugate * headDiagonalInv p) * headDiagonal p *
        (headDiagonalInv p * (rE (B31 q.1)).adjugate * B32 q.1))ᴴ * J) : WittMatrix R n m)) := by
    apply continuous_block3 continuous_const continuous_const continuous_const continuous_const
      (((continuous_const (y := Jinv)).matrix_mul hL.matrix_conjTranspose).matrix_mul
        (continuous_const (y := J))) continuous_const continuous_const continuous_const continuous_const
  have hu := continuous_block3 hleft hright hC
    (continuous_const (y := (0 : Matrix (Fin m) (Fin n) R)))
    (continuous_const (y := (1 : Matrix (Fin m) (Fin m) R))) hD
    (continuous_const (y := (0 : Square R n)))
    (continuous_const (y := (0 : Matrix (Fin n) (Fin m) R))) hE
  have hinv := ((continuous_const (y := (wittGram Jinv : WittMatrix R n m))).matrix_mul
    hu.matrix_conjTranspose).matrix_mul (continuous_const (y := (wittGram J : WittMatrix R n m)))
  exact hl.prodMk (hinv.matrix_mul continuous_snd)

set_option maxHeartbeats 1000000 in
/-- Joint compactness from the actual factorization and a compact integral matrix pair.
Each active point is recovered by a continuous map defined on all ambient input matrices. -/
theorem exists_compact_joint_of_recovery (p : Fin n → Rˣ) (J Jinv : Matrix (Fin m) (Fin m) R)
    (Q : Square R n) (K : Set (WittMatrix R n m)) (hK : IsCompact K)
    (rE rA : Square R n → Square R n) (he : Continuous rE) (ha : Continuous rA)
    (hrec : ∀ E A, LowerUnitriangular E → UpperUnitriangular A →
      rE (lowerLeftEntry E A (fun j => (p j : R))) = E ∧
      rA (lowerLeftEntry E A (fun j => (p j : R))) = A) :
    ∃ C : Set (WittMatrix R n m × WittMatrix R n m), IsCompact C ∧
      ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ (u₁ u₂ : WittUpper R n m) (L : Matrix (Fin m) (Fin m) R),
        LowerUnitriangular u₁.E → UpperUnitriangular u₂.A →
        u₁.matrixᴴ * wittGram J * u₁.matrix = wittGram J →
        k₁ * wittAdjoint J Jinv k₂ = u₁.matrix * headMiddle (headDiagonal p) Q L * u₂.matrix →
        (middleOnly (Jinv * Lᴴ * J), wittAdjoint J Jinv u₁.matrix * k₁) ∈ C := by
  let output (q : WittMatrix R n m × WittMatrix R n m) := recoverPair p J Jinv rE rA q.1 q.2
  let input (q : WittMatrix R n m × WittMatrix R n m) : WittMatrix R n m × WittMatrix R n m :=
    (q.1 * wittAdjoint J Jinv q.2, q.1)
  have hAdj : Continuous (fun k : WittMatrix R n m => wittAdjoint J Jinv k) :=
    ((continuous_const (y := (wittGram Jinv : WittMatrix R n m))).matrix_mul
      continuous_id.matrix_conjTranspose).matrix_mul
      (continuous_const (y := (wittGram J : WittMatrix R n m)))
  have hmap : Continuous input := by
    unfold input
    exact (continuous_fst.matrix_mul (hAdj.comp continuous_snd)).prodMk continuous_fst
  have ho : Continuous output := continuous_recoverPair p J Jinv rE rA he ha
  refine ⟨(output ∘ input) '' (K ×ˢ K), (hK.prod hK).image (ho.comp hmap), ?_⟩
  intro k₁ hk₁ k₂ hk₂ u₁ u₂ L hE hA hG hprod
  refine ⟨(k₁, k₂), ⟨hk₁, hk₂⟩, ?_⟩
  simp only [Function.comp_apply, input, output]
  exact recoverPair_eq p J Jinv Q rE rA u₁ u₂ L (k₁ * wittAdjoint J Jinv k₂) k₁ hE hA hG hprod hrec

#print axioms exists_compact_joint_of_recovery

end LiuOrbitalSupport
