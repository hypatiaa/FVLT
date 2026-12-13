import Mathlib

/-! Independent specialization of OpenAI, The extended Riemann hypothesis for Dedekind
zeta functions, §§19.2–19.4, 20.7.4. The order of matrix products is significant.
The threshold for n slots is ratio ≥ b^n, i.e. log displacement ≥ n log b. -/
namespace FVLT.Windows
open Matrix

section algebra
variable {R : Type*} [Ring R]

/-- Lemma 19.3 at k=2. W₁ cancels even in a noncommutative ring. -/
theorem bit_two (M U V W : R) (h : M * M = M) :
    M = 3 * (M*M + 2*U*M + V) - 2 * (M*M*M + 3*U*(M*M) + 3*V*M + W)
      + V * (6*M - 3) + 2*W := by
  simp only [h]
  noncomm_ring

/-- Three bins ordered from high to low. An exterior slot can be absorbed
without changing the middle factor. This is the absorption step of 19.2. -/
theorem absorb_low (H F L D : R) :
    (H * F * L) * D = H * F * (L * D) := mul_assoc _ _ _

/-- The mixed coefficient of E after subtracting the product of the two
outer factors, when one slot is low and the other high. -/
theorem separated_pair (low high : R) (h : Commute low high) :
    low * high - high * low = 0 := sub_eq_zero.mpr h.eq

/-- A nonzero nilpotent raising operator cannot itself serve as the bit. -/
theorem nilpotent_bit (L : R) (h : L * L = 0) (e : L * L = L) : L = 0 :=
  e.symm.trans h
end algebra

section split
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℤ

/-- Pullback convention. Input j to output i has displacement log(d j/d i). -/
def fast (d : ι → ℕ) (b n : ℕ) (A : Mat ι) : Mat ι :=
  Matrix.of fun i j => if b^n * d i ≤ d j then A i j else 0

/-- Fast inverse coefficients determined by requiring S = W E to be slow.
The n slots all carry the same idempotent, but remain distinct slots. -/
def w1 (d : ι → ℕ) (b : ℕ) (M : Mat ι) := -fast d b 1 M
def r2 (d : ι → ℕ) (b : ℕ) (M : Mat ι) := M*M + 2*w1 d b M*M
def w2 (d : ι → ℕ) (b : ℕ) (M : Mat ι) := -fast d b 2 (r2 d b M)
def r3 (d : ι → ℕ) (b : ℕ) (M : Mat ι) :=
  M*M*M + 3*w1 d b M*(M*M) + 3*w2 d b M*M
def w3 (d : ι → ℕ) (b : ℕ) (M : Mat ι) := -fast d b 3 (r3 d b M)

theorem high_entry (d : ι → ℕ) (b : ℕ) (M : Mat ι) (h : M*M = M)
    (i j : ι) (h2 : b^2 * d i ≤ d j) (h3 : b^3 * d i ≤ d j) :
    M i j = (w2 d b M * (6*M - 3)) i j + 2 * w3 d b M i j := by
  have hs2 : (r2 d b M + w2 d b M) i j = 0 := by
    simp only [w2, Matrix.add_apply, Matrix.neg_apply, fast, of_apply, ite_eq_left h2, add_neg_cancel]
  have hs3 : (r3 d b M + w3 d b M) i j = 0 := by
    simp only [w3, Matrix.add_apply, Matrix.neg_apply, fast, of_apply, ite_eq_left h3, add_neg_cancel]
  have he : M = (3:ℤ) • (r2 d b M + w2 d b M) - (2:ℤ) • (r3 d b M + w3 d b M)
      + w2 d b M * (6*M - 3) + (2:ℤ) • w3 d b M := by
    simp only [zsmul_eq_mul, Int.cast_ofNat, r2, r3]
    exact bit_two _ _ _ _ h
  have he' := congrArg (fun A : Mat ι => A i j) he
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at he'
  rw [Matrix.add_apply] at hs2 hs3
  rw [hs2, hs3] at he'
  simpa using he'

end split
#print axioms bit_two
#print axioms high_entry
end FVLT.Windows
