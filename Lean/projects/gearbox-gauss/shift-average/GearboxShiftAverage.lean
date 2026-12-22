import GearboxMetaplecticGeneral
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Hexagon 2612.05861v1, Lemma IV.2. Indices are ordered input, output
for phases and row (output), column (input) for matrices. -/
noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage
open scoped Matrix
variable {N : ℕ} [NeZero N]

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev Angle (N : ℕ) := Fin N → Fin N → ℝ

def cis (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

lemma cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma cis_neg (s : ℝ) : cis (-s) = star (cis s) := by
  rw [cis, cis, Complex.star_def, ← Complex.exp_conj]
  simp

lemma cis_cancel (s : ℝ) : cis s * star (cis s) = 1 := by
  rw [← cis_neg, ← cis_add, add_neg_cancel]
  simp [cis]

def χ (z : Fin N) : ℂ := omega N ^ z.val

omit [NeZero N] in
lemma reduce (hn : 2 ≤ N) (m : ℕ) : omega N ^ (m % N) = omega N ^ m := by
  calc
    _ = omega N ^ (m % N + N * (m / N)) := by
      rw [pow_add, pow_mul, (omega_prim N hn).pow_eq_one, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

omit [NeZero N] in
lemma chi_add (hn : 2 ≤ N) (s t : Fin N) : χ (s+t) = χ s * χ t := by
  unfold χ
  rw [Fin.val_add, reduce hn, pow_add]

omit [NeZero N] in
lemma entry (hn : 2 ≤ N) (x y : Fin N) : F N y x = χ (x*y) := by
  unfold F χ
  rw [Fin.val_mul, reduce hn, Nat.mul_comm]

def scale (N : ℕ) : ℂ := (Real.sqrt N : ℂ)⁻¹
def V (φ : Angle N) : Mat N := fun y x => scale N * cis (φ x y)

/-- The second equality of (14), with the first built into V. -/
def Split (φ R : Angle N) : Prop :=
  ∀ x y, S N y x = cis (R x y) * V φ y x

omit [NeZero N] in
lemma scale_sq : scale N * scale N = (N : ℂ)⁻¹ := by
  have h : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  unfold scale
  rw [← sq, inv_pow, h]

lemma split_iff (hn : 2 ≤ N) (φ R : Angle N) :
    Split φ R ↔ ∀ x y, cis (φ x y + R x y) = χ (x*y) := by
  have h : scale N ≠ 0 := by
    intro he
    have hs := scale_sq (N := N)
    rw [he, zero_mul] at hs
    exact (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : ℂ) ≠ 0)) hs.symm
  have hs (x y : Fin N) : S N y x = scale N * χ (x*y) := by
    change scale N * F N y x = _
    rw [entry hn]
  unfold Split
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [hs, cis_add]
  change scale N * χ (x*y) = cis (R x y) * (scale N * cis (φ x y)) ↔ _
  rw [mul_comm (cis (R x y)), mul_assoc, mul_right_inj' h, eq_comm]

/-- Eq. (18) together with the two short phases. -/
def angle (φ R : Angle N) (x y a t : Fin N) : ℝ :=
  φ x t - φ a (y-t) + (R (x+a) (y-t) + R x t - R a (y-t))

lemma correction (hn : 2 ≤ N) {φ R : Angle N} (h : Split φ R)
    (x y a t : Fin N) :
    cis (angle φ R x y a t) = F N y x * star (cis (φ (x+a) (y-t))) := by
  have hp := (split_iff hn φ R).mp h
  have he : angle φ R x y a t =
      ((φ x t + R x t) + (φ (x+a) (y-t) + R (x+a) (y-t))) +
      (-(φ a (y-t) + R a (y-t))) + (-φ (x+a) (y-t)) := by
    unfold angle
    ring
  rw [he, cis_add, cis_add, cis_add, cis_neg, cis_neg, hp, hp, hp,
      ← chi_add hn, show x*t + (x+a)*(y-t) = x*y + a*(y-t) by rw [add_mul, ← add_assoc, ← mul_add, add_sub_cancel],
      chi_add hn, entry hn, mul_assoc (χ (x*y)), ← hp a (y-t), cis_cancel, mul_one]

lemma reindex (f : Fin N → Fin N → ℂ) (x y : Fin N) :
    (∑ a : Fin N, ∑ t : Fin N, f (x+a) (y-t)) =
      ∑ u : Fin N, ∑ v : Fin N, f u v := by
  calc
    _ = ∑ a : Fin N, ∑ v : Fin N, f (x+a) v := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Equiv.subLeft y).sum_comp (f (x+a))
    _ = _ := Equiv.sum_comp (Equiv.addLeft x) (fun u => ∑ v : Fin N, f u v)

omit [NeZero N] in
lemma trace_formula (φ : Angle N) (A : Mat N) :
    Matrix.trace ((V φ)ᴴ * A) =
    scale N * ∑ u : Fin N, ∑ v : Fin N, star (cis (φ u v)) * A v u := by
  have hs : star (scale N) = scale N := by
    rw [scale, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, V, star_mul, hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

def average (φ R : Angle N) (A : Mat N) (x y : Fin N) : ℂ :=
  ((N : ℂ)⁻¹)^2 * ∑ a : Fin N, ∑ t : Fin N,
    cis (angle φ R x y a t) * A (y-t) (x+a)

/-- Eq. (19) for any complex matrix, assuming only Eq. (14) for the phases. -/
theorem lemma_IV_2 (hn : 2 ≤ N) {φ R : Angle N} (h : Split φ R)
    (A : Mat N) (x y : Fin N) :
    average φ R A x y = Matrix.trace ((V φ)ᴴ * A) / (N : ℂ) * S N y x := by
  let f := fun u v : Fin N => star (cis (φ u v)) * A v u
  have hav : average φ R A x y = ((N : ℂ)⁻¹)^2 *
      (F N y x * ∑ u : Fin N, ∑ v : Fin N, f u v) := by
    rw [average, ← reindex f x y]
    simp only [Finset.mul_sum, correction hn h, f, mul_assoc]
  rw [hav, trace_formula]
  change ((N : ℂ)⁻¹)^2 * (F N y x * (∑ u, ∑ v, f u v)) =
    scale N * (∑ u, ∑ v, f u v) / (N : ℂ) * (scale N * F N y x)
  rw [div_eq_mul_inv]
  generalize (∑ u, ∑ v, f u v) = z
  linear_combination -((N : ℂ)⁻¹ * F N y x * z) * (scale_sq (N := N))

/-- Full Fourier phase, in radians. -/
def full (x y : Fin N) : ℝ := 2 * Real.pi / N * (x.val * (y.val : ℝ))

omit [NeZero N] in
lemma full_cis (hn : 2 ≤ N) (x y : Fin N) : cis (full x y) = χ (x*y) := by
  rw [← entry hn]
  unfold cis full F omega
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

/-- Exact arithmetic obligation for any word decomposition, in whole turns. -/
theorem split_iff_turns (hn : 2 ≤ N) (φ R : Angle N) :
    Split φ R ↔ ∀ x y, ∃ k : ℤ,
      φ x y + R x y = full x y + (k : ℝ) * (2 * Real.pi) := by
  rw [split_iff hn]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [← full_cis hn, cis, cis, Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro k
  rw [← mul_assoc (k : ℂ), ← add_mul, mul_left_inj' Complex.I_ne_zero]
  exact_mod_cast Iff.rfl

/-- The shift average as a matrix identity. -/
theorem matrix_IV_2 (hn : 2 ≤ N) {φ R : Angle N} (h : Split φ R) (A : Mat N) :
    (fun y x => average φ R A x y : Mat N) =
      (Matrix.trace ((V φ)ᴴ * A) / (N : ℂ)) • S N := by
  apply Matrix.ext
  intro y x
  exact lemma_IV_2 hn h A x y

/-- A canonical residual works for any proposed retained phase. -/
theorem residual (hn : 2 ≤ N) (φ : Angle N) :
    Split φ (fun x y => full x y - φ x y) := by
  apply (split_iff hn _ _).mpr
  intro x y
  rw [add_sub_cancel, full_cis hn]

theorem exact_fourier (hn : 2 ≤ N) (A : Mat N) (x y : Fin N) :
    average full (fun _ _ => 0) A x y =
      Matrix.trace ((S N)ᴴ * A) / (N : ℂ) * S N y x := by
  have h : Split (full (N := N)) (fun _ _ => 0) := by
    apply (split_iff hn _ _).mpr
    intro u v
    rw [add_zero, full_cis hn]
  have hv : V (full (N := N)) = S N := by
    ext v u : 1
    simpa [cis] using (h u v).symm
  rw [lemma_IV_2 hn h, hv]

end Ratioque.GearboxGauss.ShiftAverage

#print axioms Ratioque.GearboxGauss.ShiftAverage.lemma_IV_2
#print axioms Ratioque.GearboxGauss.ShiftAverage.residual
#print axioms Ratioque.GearboxGauss.ShiftAverage.exact_fourier

#print axioms Ratioque.GearboxGauss.ShiftAverage.split_iff_turns
#print axioms Ratioque.GearboxGauss.ShiftAverage.matrix_IV_2
