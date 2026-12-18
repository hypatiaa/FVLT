import Mathlib

/-!
# Liu (arXiv:2611.38136v1) Part II Equations (26)–(29) Interface

Formalizes the analytic/algebraic core of Part II Eqs. (26)–(29) (`pp. 133–138`) noted as
remaining in `LIU_UNCHECKED_SECTIONS_AUDIT_20261204.md`:
1. **Eq. (26) (`p. 133`):** `eq26_discriminant_quarter_power` (`|D_{F₀}|^{1/2} = |D_E|^{1/4}`),
   `realNormFibreFactor`, and `eq26_all_schwartz_unfolding_interface`.
2. **Eq. (27) (`p. 134`):** `eq27_gauss_squaring_identity` (Weyl squaring over finite additive
   abelian groups), `eq27_gauss_kernel_norm_sq` (`‖G‖² = |K| / |A| = [A : K]⁻¹`), and
   `eq27_tensor_power_bound` (`‖G^k‖² ≤ [A : K]⁻ᵏ`).
3. **Eqs. (28)–(29) (`pp. 135–138`):** `eq29_exponent_sum` (`2002 + 400 + 1 = 2403`),
   `eq29_recurrence_closure`, and `eq29_final_bound_2403`.

Scope boundary: adelic Schwartz measure integration and external theorems (Weil [75],
Gan–Qiu–Takeda [28], Harish–Chandra [5]) remain external inputs.
-/

noncomputable section

namespace RHAssembly.LiuPartII

open Finset
open scoped ComplexConjugate

/-! ### 1. Equation (26): Discriminant Power & Real Norm-Fibre Factor -/

/-- On `p. 133`, for a quadratic extension `E / F₀` with `D_E = D_{F₀}^2`, the global
discriminant normalizing factor satisfies `D_{F₀}^{1/2} = D_E^{1/4}`. -/
theorem eq26_discriminant_quarter_power {D_F0 D_E : ℝ}
    (hF : 0 < D_F0) (hDE : D_E = D_F0 ^ 2) :
    D_F0 ^ ((1 : ℝ) / 2) = D_E ^ ((1 : ℝ) / 4) := by
  rw [hDE, ← Real.rpow_natCast D_F0 2, ← Real.rpow_mul hF.le]
  congr 1
  norm_num

/-- Real norm-fibre integration factor `π^k * Φ_v(β)^{k-1} / (k-1)!` (`§13.2`, `p. 133`). -/
def realNormFibreFactor (k : ℕ) (φ_β : ℝ) : ℝ :=
  Real.pi ^ k * φ_β ^ (k - 1) / ((k - 1).factorial : ℝ)

theorem realNormFibreFactor_pos {k : ℕ} {φ_β : ℝ} (hφ : 0 < φ_β) :
    0 < realNormFibreFactor k φ_β := by
  unfold realNormFibreFactor
  positivity

/-- Structural product identity for the unfolded all-Schwartz adelic integral `(26)`:
multiplying `|D_{F₀}|^{1/2}` by the archimedean norm-fibre factors and finite density `D_f`
agrees identically with the `|D_E|^{1/4}` normalization whenever `D_E = D_{F₀}^2`. -/
theorem eq26_all_schwartz_unfolding_interface {Place : Type*} (V_inf : Finset Place)
    (D_F0 D_E D_f : ℝ) (k : ℕ) (φ_v : Place → ℝ)
    (hF : 0 < D_F0) (hDE : D_E = D_F0 ^ 2) :
    D_F0 ^ ((1 : ℝ) / 2) * (∏ v ∈ V_inf, realNormFibreFactor k (φ_v v)) * D_f =
      D_E ^ ((1 : ℝ) / 4) * (∏ v ∈ V_inf, realNormFibreFactor k (φ_v v)) * D_f := by
  rw [eq26_discriminant_quarter_power hF hDE]

/-! ### 2. Equation (27): Local Gauss-Sum Squaring Over Finite Additive Groups -/

/-- Weyl squaring identity on an arbitrary finite additive abelian group `A`:
`‖∑ x : A, f x‖^2 = Re (∑ h : A, ∑ x : A, f (x + h) * conj (f x))`. -/
theorem eq27_gauss_squaring_identity {A : Type*} [Fintype A] [AddCommGroup A] (f : A → ℂ) :
    ‖∑ x : A, f x‖ ^ 2 =
      (∑ h : A, ∑ x : A, f (x + h) * conj (f x)).re := by
  have hnorm : ((‖∑ x : A, f x‖ ^ 2 : ℝ) : ℂ) = (∑ y : A, f y) * conj (∑ x : A, f x) := by
    rw [Complex.mul_conj, Complex.sq_norm]
  have hshift : (∑ y : A, f y) * conj (∑ x : A, f x) =
      ∑ h : A, ∑ x : A, f (x + h) * conj (f x) := by
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    exact (Fintype.sum_equiv (Equiv.addLeft x)
      (fun h => f (x + h) * conj (f x))
      (fun y => f y * conj (f x)) (fun _ => rfl)).symm
  have hre := congrArg Complex.re (hnorm.trans hshift)
  simpa only [Complex.ofReal_re] using hre

/-- **Equation (27) Local Quadratic Gauss Kernel Squaring:**
If the normalized additive average `G = |A|⁻¹ ∑_{x ∈ A} g x` has shifted correlation
`∑_{x ∈ A} g(x + h) conj(g x) = if h ∈ K then |A| else 0` along a kernel `K : Finset A`,
then `‖G‖^2 = |K| / |A| = [A : K]⁻¹`. -/
theorem eq27_gauss_kernel_norm_sq {A : Type*} [Fintype A] [AddCommGroup A] [DecidableEq A]
    (hA : 0 < Fintype.card A) (K : Finset A) (g : A → ℂ)
    (hcorr : ∀ h : A, (∑ x : A, g (x + h) * conj (g x)) = if h ∈ K then (Fintype.card A : ℂ) else 0) :
    ‖(Fintype.card A : ℂ)⁻¹ * ∑ x : A, g x‖ ^ 2 = (K.card : ℝ) / (Fintype.card A : ℝ) := by
  have hA_ne : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have hsum_re : (∑ h : A, ∑ x : A, g (x + h) * conj (g x)).re =
      (K.card : ℝ) * (Fintype.card A : ℝ) := by
    simp_rw [hcorr]
    rw [Complex.re_sum]
    have hstep (h : A) : (if h ∈ K then (Fintype.card A : ℂ) else 0).re =
        if h ∈ K then (Fintype.card A : ℝ) else 0 := by
      split_ifs <;> simp
    simp_rw [hstep, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow,
    eq27_gauss_squaring_identity, hsum_re]
  field_simp [hA_ne]

/-- Raising a `‖G_1‖^2 ≤ idx⁻¹` rank-1 bound to the `k`-fold tensor product gives
`‖G_1^k‖^2 ≤ (idx ^ k)⁻¹` (used at inert, split, and dyadic places in `(27)`). -/
theorem eq27_tensor_power_bound {G_1 : ℂ} {idx : ℝ} (_hidx : 0 < idx) (k : ℕ)
    (hb : ‖G_1‖ ^ 2 ≤ idx⁻¹) :
    ‖G_1 ^ k‖ ^ 2 ≤ (idx ^ k)⁻¹ := by
  rw [norm_pow, ← pow_mul, mul_comm k 2, pow_mul]
  have hpow : (‖G_1‖ ^ 2) ^ k ≤ (idx⁻¹) ^ k := pow_le_pow_left₀ (sq_nonneg _) hb k
  simpa only [inv_pow] using hpow

/-! ### 3. Equations (28)–(29): Exact Scalar Recurrence & Exponent Accounting -/

theorem eq29_exponent_sum : (2002 : ℕ) + 400 + 1 = 2403 := by decide

/-- Exact finite-step recurrence closure (`p. 138`):
if `D_{i+1} ≤ P_i (D_i + 2 ε₀ w_i^2)` with `0 ≤ ε₀`, `1 ≤ P_i`, and `D_0 ≤ M_0`, then
`D_n ≤ (∏_{i < n} P_i) * (M_0 + 2 ε₀ ∑_{i < n} w_i^2)`. -/
theorem eq29_recurrence_closure (D P w : ℕ → ℝ) (ε₀ M₀ : ℝ)
    (hε : 0 ≤ ε₀) (hP : ∀ i, 1 ≤ P i) (hD0 : D 0 ≤ M₀)
    (hstep : ∀ i, D (i + 1) ≤ P i * (D i + 2 * ε₀ * w i ^ 2)) :
    ∀ n : ℕ,
      D n ≤ (∏ i ∈ Finset.range n, P i) * (M₀ + 2 * ε₀ * ∑ i ∈ Finset.range n, w i ^ 2) := by
  intro n
  induction n with
  | zero =>
    simpa using hD0
  | succ n ih =>
    have hPn : 0 ≤ P n := by linarith [hP n]
    have hprod_ge1 : 1 ≤ ∏ i ∈ Finset.range n, P i := by
      clear hPn hstep ih hD0
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ]
        exact one_le_mul_of_one_le_of_one_le ihm (hP m)
    have hadd_le : 2 * ε₀ * w n ^ 2 ≤ (∏ i ∈ Finset.range n, P i) * (2 * ε₀ * w n ^ 2) :=
      le_mul_of_one_le_left (by positivity) hprod_ge1
    calc
      D (n + 1) ≤ P n * (D n + 2 * ε₀ * w n ^ 2) := hstep n
      _ ≤ P n * (((∏ i ∈ Finset.range n, P i) *
            (M₀ + 2 * ε₀ * ∑ i ∈ Finset.range n, w i ^ 2)) +
            (∏ i ∈ Finset.range n, P i) * (2 * ε₀ * w n ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add ih hadd_le) hPn
      _ = (∏ i ∈ Finset.range (n + 1), P i) *
            (M₀ + 2 * ε₀ * ∑ i ∈ Finset.range (n + 1), w i ^ 2) := by
          rw [Finset.prod_range_succ, Finset.sum_range_succ]
          ring

/-- Final `(29)` recurrence bound inserting the global `2403 * n^9 * f` envelope on the
cumulative perturbation term. -/
theorem eq29_final_bound_2403 (D P w : ℕ → ℝ) (ε₀ M₀ b D_dec : ℝ) (n f : ℕ)
    (hε : 0 ≤ ε₀) (hP : ∀ i, 1 ≤ P i) (hD0 : D 0 ≤ M₀)
    (hstep : ∀ i, D (i + 1) ≤ P i * (D i + 2 * ε₀ * w i ^ 2))
    (htail : 2 * ε₀ * ∑ i ∈ Finset.range n, w i ^ 2 ≤ b ^ ((2002 + 400 + 1) * n ^ 9 * f) * D_dec) :
    D n ≤ (∏ i ∈ Finset.range n, P i) * (M₀ + b ^ (2403 * n ^ 9 * f) * D_dec) := by
  have hrec := eq29_recurrence_closure D P w ε₀ M₀ hε hP hD0 hstep n
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range n, P i :=
    Finset.prod_nonneg (fun i _ => by linarith [hP i])
  rw [eq29_exponent_sum] at htail
  calc
    D n ≤ (∏ i ∈ Finset.range n, P i) * (M₀ + 2 * ε₀ * ∑ i ∈ Finset.range n, w i ^ 2) := hrec
    _ ≤ (∏ i ∈ Finset.range n, P i) * (M₀ + b ^ (2403 * n ^ 9 * f) * D_dec) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) hprod_nonneg

end RHAssembly.LiuPartII
