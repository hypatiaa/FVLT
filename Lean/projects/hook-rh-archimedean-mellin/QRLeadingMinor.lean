import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin

open scoped BigOperators

namespace HookRH.Archimedean

variable {K : Type*} [CommRing K] {n h : ℕ}

/-- The first `h` rows and columns, in their original order. -/
def leadingBlock (A : Matrix (Fin n) (Fin n) K) (hn : h ≤ n) :
    Matrix (Fin h) (Fin h) K :=
  A.submatrix (Fin.castLE hn) (Fin.castLE hn)

/-- A term outside the leading block vanishes because the right factor is upper triangular. -/
theorem leadingBlock_mul_upperTriangular
    (Q R : Matrix (Fin n) (Fin n) K) (hn : h ≤ n) (hR : R.IsUpperTriangular) :
    leadingBlock (Q * R) hn = leadingBlock Q hn * leadingBlock R hn := by
  classical
  let e : Fin h ↪ Fin n := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
  ext i j
  change (∑ k : Fin n, Q (e i) k * R k (e j)) =
    ∑ k : Fin h, Q (e i) (e k) * R (e k) (e j)
  rw [← Finset.sum_map (s := (Finset.univ : Finset (Fin h))) (e := e)
    (f := fun k : Fin n => Q (e i) k * R k (e j))]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  have hkh : h ≤ k.val := by
    by_contra! hlt
    apply hk
    exact Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hlt : e j < k := Nat.lt_of_lt_of_le j.isLt hkh
  rw [hR hlt, mul_zero]

/-- A leading principal minor of a QR product separates into its Q minor and
the corresponding leading diagonal product of R. -/
theorem det_leadingBlock_mul_upperTriangular
    (Q R : Matrix (Fin n) (Fin n) K) (hn : h ≤ n) (hR : R.IsUpperTriangular) :
    (leadingBlock (Q * R) hn).det =
      (leadingBlock Q hn).det * ∏ i : Fin h, R (Fin.castLE hn i) (Fin.castLE hn i) := by
  have hBlock : (leadingBlock R hn).IsUpperTriangular :=
    fun _ _ hij => hR hij
  rw [leadingBlock_mul_upperTriangular Q R hn hR, Matrix.det_mul,
    Matrix.det_of_isUpperTriangular hBlock]
  rfl

/-- Product over a leading diagonal, expressed using indices in the full matrix. -/
theorem prod_castLE_eq_prod_Iic {M : Type*} [CommMonoid M] (d : Fin n → M) (j : Fin n) :
    (∏ i : Fin (j.val + 1), d (Fin.castLE (Nat.succ_le_of_lt j.isLt) i)) =
      ∏ i ∈ Finset.Iic j, d i := by
  let e : Fin (j.val + 1) ↪ Fin n :=
    ⟨Fin.castLE (Nat.succ_le_of_lt j.isLt), Fin.castLE_injective _⟩
  change (∏ i : Fin (j.val + 1), d (e i)) = _
  rw [← Finset.prod_map (e := e) (f := d)]
  congr 1
  ext i
  rw [Finset.mem_map, Finset.mem_Iic]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact Nat.le_of_lt_succ k.isLt
  · intro hi
    exact ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- The diagonal at top index `i` occurs in exactly `n - i` proper leading minors
of an `(n + 1)`-square matrix. -/
theorem staircase_diagonal_exponents {M : Type*} [CommMonoid M]
    (d : Fin (n + 1) → M) (B D : ℕ) :
    (∏ i, d i) ^ B * (∏ j ∈ Finset.Iio (Fin.last n), (∏ i ∈ Finset.Iic j, d i) ^ D) =
      ∏ i, d i ^ (B + (n - i.val) * D) := by
  simp_rw [← Finset.prod_pow]
  rw [Finset.prod_comm' (s' := fun i => Finset.Ico i (Fin.last n))
    (t' := Finset.univ) (f := fun _ i => d i ^ D)]
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.prod_const, Fin.card_Ico, Fin.val_last, ← pow_mul, Nat.mul_comm D, ← pow_add]
  · intro j i
    simp only [Finset.mem_Iio, Finset.mem_Iic, Finset.mem_Ico, Finset.mem_univ,
      and_true]
    exact and_comm

/-- Staircase polynomial with one full determinant of exponent `B` and all
proper nonempty leading principal minors of common exponent `D`. -/
def staircasePoly (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (B D : ℕ) : K :=
  A.det ^ B *
    ∏ j ∈ Finset.Iio (Fin.last n),
      (leadingBlock A (Nat.succ_le_of_lt j.isLt)).det ^ D

/-- The staircase polynomial separates on multiplication by an upper
triangular matrix. For Hook-RH take `D = Δ - 1`. -/
theorem staircasePoly_mul_upperTriangular
    (Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (B D : ℕ) (hR : R.IsUpperTriangular) :
    staircasePoly (Q * R) B D =
      staircasePoly Q B D * ∏ i : Fin (n + 1), R i i ^ (B + (n - i.val) * D) := by
  unfold staircasePoly
  rw [Matrix.det_mul, Matrix.det_of_isUpperTriangular hR, mul_pow]
  have hminor (j : Fin (n + 1)) :
      (leadingBlock (Q * R) (Nat.succ_le_of_lt j.isLt)).det ^ D =
        (leadingBlock Q (Nat.succ_le_of_lt j.isLt)).det ^ D *
          (∏ i ∈ Finset.Iic j, R i i) ^ D := by
    rw [det_leadingBlock_mul_upperTriangular Q R _ hR,
      prod_castLE_eq_prod_Iic (fun i : Fin (n + 1) => R i i) j, mul_pow]
  simp_rw [hminor, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm, staircase_diagonal_exponents]

/-- The squared polynomial weight is the Q weight times a monomial in
the squared diagonal norms of R, indexed from the bottom to the top. -/
theorem staircasePoly_normSq_mul_upperTriangular
    (Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (B D : ℕ) (hR : R.IsUpperTriangular) :
    ‖staircasePoly (Q * R) B D‖ ^ 2 =
      ‖staircasePoly Q B D‖ ^ 2 *
        ∏ u : Fin (n + 1), (‖R u.rev u.rev‖ ^ 2) ^ (B + u.val * D) := by
  rw [staircasePoly_mul_upperTriangular Q R B D hR, norm_mul, mul_pow,
    norm_prod, ← Finset.prod_pow]
  let f (i : Fin (n + 1)) : ℝ := (‖R i i‖ ^ (B + (n - i.val) * D)) ^ 2
  simp_rw [norm_pow]
  have hreindex : (∏ i : Fin (n + 1), f i) = ∏ u : Fin (n + 1), f u.rev := by
    symm
    exact Equiv.prod_comp Fin.revPerm f
  change _ * (∏ i : Fin (n + 1), f i) = _
  rw [hreindex]
  congr 1
  apply Finset.prod_congr rfl
  intro u _
  have hu : (n - u.rev.val) = u.val := by
    rw [Fin.val_rev]
    have := u.isLt
    omega
  simp only [f, hu]
  exact pow_right_comm _ _ _

/-- With bottom-to-top rank `u`, the unweighted factor `u` in the
Gamma density and the polynomial tilt give the predicted staircase shape. -/
theorem staircase_gamma_shape (B Δ u : ℕ) (hΔ : 0 < Δ) :
    (u + 1) + (B + u * (Δ - 1)) = B + 1 + Δ * u := by
  have h := Nat.mul_succ u (Δ - 1)
  have hPred : Δ - 1 + 1 = Δ := by omega
  change u * (Δ - 1 + 1) = u * (Δ - 1) + u at h
  rw [hPred] at h
  rw [Nat.mul_comm Δ]
  omega

end HookRH.Archimedean
