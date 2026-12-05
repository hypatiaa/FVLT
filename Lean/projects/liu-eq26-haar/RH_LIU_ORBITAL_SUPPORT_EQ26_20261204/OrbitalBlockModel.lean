import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix

/-! Liu §10.4 in the ordered Witt basis `(e, W, e*)`. -/

open scoped Matrix

namespace LiuOrbitalSupport

abbrev WittIndex (n m : ℕ) := Fin n ⊕ (Fin m ⊕ Fin n)
abbrev WittMatrix (R : Type*) (n m : ℕ) := Matrix (WittIndex n m) (WittIndex n m) R

section Blocks

variable {R : Type*} {n m : ℕ}

def block3 (a : Matrix (Fin n) (Fin n) R) (b : Matrix (Fin n) (Fin m) R)
    (c : Matrix (Fin n) (Fin n) R) (d : Matrix (Fin m) (Fin n) R)
    (e : Matrix (Fin m) (Fin m) R) (f : Matrix (Fin m) (Fin n) R)
    (g : Matrix (Fin n) (Fin n) R) (h : Matrix (Fin n) (Fin m) R)
    (i : Matrix (Fin n) (Fin n) R) : WittMatrix R n m :=
  Matrix.of fun r s =>
    Sum.elim (fun x => Sum.elim (a x) (Sum.elim (b x) (c x)) s)
      (Sum.elim (fun x => Sum.elim (d x) (Sum.elim (e x) (f x)) s)
        (fun x => Sum.elim (g x) (Sum.elim (h x) (i x)) s)) r

abbrev B11 (M : WittMatrix R n m) := M.submatrix Sum.inl Sum.inl
abbrev B13 (M : WittMatrix R n m) := M.submatrix Sum.inl (Sum.inr ∘ Sum.inr)
abbrev B21 (M : WittMatrix R n m) := M.submatrix (Sum.inr ∘ Sum.inl) Sum.inl
abbrev B22 (M : WittMatrix R n m) := M.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
abbrev B23 (M : WittMatrix R n m) := M.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
abbrev B31 (M : WittMatrix R n m) := M.submatrix (Sum.inr ∘ Sum.inr) Sum.inl
abbrev B32 (M : WittMatrix R n m) := M.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl)
abbrev B33 (M : WittMatrix R n m) := M.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)

private theorem block3_mul [Semiring R]
    (a c g i a' c' g' i' : Matrix (Fin n) (Fin n) R)
    (b h b' h' : Matrix (Fin n) (Fin m) R)
    (d f d' f' : Matrix (Fin m) (Fin n) R)
    (e e' : Matrix (Fin m) (Fin m) R) :
    block3 a b c d e f g h i * block3 a' b' c' d' e' f' g' h' i' =
      block3 (a*a'+b*d'+c*g') (a*b'+b*e'+c*h') (a*c'+b*f'+c*i')
        (d*a'+e*d'+f*g') (d*b'+e*e'+f*h') (d*c'+e*f'+f*i')
        (g*a'+h*d'+i*g') (g*b'+h*e'+i*h') (g*c'+h*f'+i*i') := by
  ext x y
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
    simp only [block3, Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_sum_type, Matrix.add_apply, add_assoc]

private theorem block3_conjTranspose [Star R]
    (a c g i : Matrix (Fin n) (Fin n) R) (b h : Matrix (Fin n) (Fin m) R)
    (d f : Matrix (Fin m) (Fin n) R) (e : Matrix (Fin m) (Fin m) R) :
    (block3 a b c d e f g h i)ᴴ = block3 aᴴ dᴴ gᴴ bᴴ eᴴ hᴴ cᴴ fᴴ iᴴ := by
  ext x y
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> rfl

def wittGram [Zero R] [One R] (J : Matrix (Fin m) (Fin m) R) : WittMatrix R n m :=
  block3 0 0 1 0 J 0 1 0 0

def upperWitt [Zero R] [One R] (A C E : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) (D : Matrix (Fin m) (Fin n) R) : WittMatrix R n m :=
  block3 A B C 0 1 D 0 0 E

def headMiddle [Zero R] (P Q : Matrix (Fin n) (Fin n) R)
    (L : Matrix (Fin m) (Fin m) R) : WittMatrix R n m := block3 0 0 Q 0 L 0 P 0 0

def middleOnly [Zero R] [One R] (L : Matrix (Fin m) (Fin m) R) : WittMatrix R n m :=
  block3 1 0 0 0 L 0 0 0 1

def wittAdjoint [Semiring R] [Star R] (J Jinv : Matrix (Fin m) (Fin m) R)
    (M : WittMatrix R n m) : WittMatrix R n m := wittGram Jinv * Mᴴ * wittGram J

theorem wittGram_leftInverse [Semiring R] (J Jinv : Matrix (Fin m) (Fin m) R)
    (hJ : Jinv * J = 1) : (wittGram Jinv : WittMatrix R n m) * wittGram J = 1 := by
  simp only [wittGram, block3_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero, hJ]
  ext x y
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
    simp [block3, Matrix.one_apply]

theorem middleOnly_mul [Semiring R] (L L' : Matrix (Fin m) (Fin m) R) :
    (middleOnly L : WittMatrix R n m) * middleOnly L' = middleOnly (L * L') := by
  simp only [middleOnly, block3_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]

theorem headMiddle_middleOnly [Semiring R] (P Q : Matrix (Fin n) (Fin n) R)
    (L : Matrix (Fin m) (Fin m) R) :
    headMiddle P Q 1 * middleOnly L = headMiddle P Q L := by
  simp only [headMiddle, middleOnly, block3_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]

theorem wittAdjoint_middleOnly [CommRing R] [StarRing R]
    (J Jinv L : Matrix (Fin m) (Fin m) R) :
    wittAdjoint J Jinv (middleOnly L) = (middleOnly (Jinv * Lᴴ * J) : WittMatrix R n m) := by
  simp only [wittAdjoint, wittGram, middleOnly, block3_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_one, block3_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]

/-- In a Gram-preserving matrix realization the adjoint recovers an existing inverse. -/
theorem wittAdjoint_eq_inverse [CommRing R] [StarRing R]
    (J Jinv : Matrix (Fin m) (Fin m) R) (hJ : Jinv * J = 1)
    (M N : WittMatrix R n m) (hMN : M * N = 1)
    (hGram : Mᴴ * wittGram J * M = wittGram J) : wittAdjoint J Jinv M = N := by
  have hi : wittAdjoint J Jinv M * M = 1 := by
    unfold wittAdjoint
    rw [show wittGram Jinv * Mᴴ * wittGram J * M =
      wittGram Jinv * (Mᴴ * wittGram J * M) by simp only [mul_assoc], hGram,
      wittGram_leftInverse J Jinv hJ]
  calc
    wittAdjoint J Jinv M = wittAdjoint J Jinv M * (M * N) := by rw [hMN, mul_one]
    _ = N := by rw [← mul_assoc, hi, one_mul]

/-- The blocks used by the recovery. The upper-right Weyl block `Q` drops out of all six. -/
theorem orbital_block_entries [Semiring R]
    (A₁ C₁ E₁ A₂ C₂ E₂ P Q : Matrix (Fin n) (Fin n) R)
    (B₁ B₂ : Matrix (Fin n) (Fin m) R) (D₁ D₂ : Matrix (Fin m) (Fin n) R)
    (L : Matrix (Fin m) (Fin m) R) (M : WittMatrix R n m)
    (hM : M = upperWitt A₁ C₁ E₁ B₁ D₁ * headMiddle P Q L * upperWitt A₂ C₂ E₂ B₂ D₂) :
    B31 M = E₁ * P * A₂ ∧ B32 M = E₁ * P * B₂ ∧
      B21 M = D₁ * P * A₂ ∧ B22 M = L + D₁ * P * B₂ ∧
      B11 M = C₁ * P * A₂ ∧ B33 M = E₁ * P * C₂ := by
  rw [hM]
  simp only [upperWitt, headMiddle, block3_mul, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl, rfl, rfl, add_comm _ _, rfl, rfl⟩

/-- The two Gram equations that determine the complementary blocks of `u₁`. -/
theorem upperWitt_gram_entries [CommRing R] [StarRing R]
    (A C E : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (D : Matrix (Fin m) (Fin n) R) (J : Matrix (Fin m) (Fin m) R)
    (hu : (upperWitt A C E B D)ᴴ * wittGram J * upperWitt A C E B D = wittGram J) :
    Eᴴ * A = 1 ∧ Eᴴ * B + Dᴴ * J = 0 := by
  simp only [upperWitt, wittGram, block3_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_one, block3_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    Matrix.one_mul, Matrix.mul_one] at hu
  exact ⟨congrArg B31 hu, congrArg B32 hu⟩

open Set Topology in
theorem continuous_block3 [TopologicalSpace R] {X : Type*} [TopologicalSpace X]
    {a c g i : X → Matrix (Fin n) (Fin n) R} {b h : X → Matrix (Fin n) (Fin m) R}
    {d f : X → Matrix (Fin m) (Fin n) R} {e : X → Matrix (Fin m) (Fin m) R}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) (he : Continuous e) (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) (hi : Continuous i) :
    Continuous (fun x => block3 (a x) (b x) (c x) (d x) (e x) (f x) (g x) (h x) (i x)) := by
  apply continuous_matrix
  intro u v
  rcases u with u | (u | u) <;> rcases v with v | (v | v)
  exacts [ha.matrix_elem u v, hb.matrix_elem u v, hc.matrix_elem u v,
    hd.matrix_elem u v, he.matrix_elem u v, hf.matrix_elem u v,
    hg.matrix_elem u v, hh.matrix_elem u v, hi.matrix_elem u v]

#print axioms orbital_block_entries
#print axioms upperWitt_gram_entries
#print axioms wittAdjoint_eq_inverse

end Blocks

end LiuOrbitalSupport
