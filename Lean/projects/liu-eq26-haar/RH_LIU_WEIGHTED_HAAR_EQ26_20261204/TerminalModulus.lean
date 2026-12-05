import Mathlib

/-! The terminal additive modulus in Liu §§10.4 and 13.3.

The local scalar is the actual distributive Haar character. The split-place
count and local Haar calibrations are the arithmetic inputs.
-/

open MeasureTheory
open scoped BigOperators ENNReal NNReal Pointwise Matrix

namespace LiuTerminalModulus

section Coordinates

variable {K : Type*} [Field K]

/-- The marked two-coordinate block with columns equal to the signature-normalized
basis vectors in the glued basis. The remaining source vectors are unchanged. -/
def signatureBasisInGlued (π barπ : K) : Matrix (Fin 2) (Fin 2) K :=
  !![barπ, 0; -π⁻¹, π⁻¹]

theorem signatureBasisInGlued_det (π barπ : K) :
    (signatureBasisInGlued π barπ).det = barπ / π := by
  simp [signatureBasisInGlued, Matrix.det_fin_two_of, div_eq_mul_inv]

/-- Inserting unchanged source columns leaves the marked determinant ratio intact. -/
theorem full_signatureBasisInGlued_det {ι : Type*} [Fintype ι] [DecidableEq ι] (π barπ : K) :
    (Matrix.fromBlocks (1 : Matrix ι ι K) 0 0 (signatureBasisInGlued π barπ)).det =
      barπ / π := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, signatureBasisInGlued_det]

/-- The inverse change expresses the glued basis vectors in the
signature-normalized basis. -/
def gluedBasisInSignature (π barπ N : K) : Matrix (Fin 2) (Fin 2) K :=
  !![barπ⁻¹, 0; π / N, π]

theorem gluedBasisInSignature_det (π barπ N : K) :
    (gluedBasisInSignature π barπ N).det = π / barπ := by
  simp [gluedBasisInSignature, Matrix.det_fin_two_of, div_eq_mul_inv, mul_comm]

/-- The last component of the vector with marked entry `t`, read along `z/π`. -/
theorem signature_last_coordinate (π barπ N t : K)
    (hπ : π ≠ 0) (hbar : barπ ≠ 0) (hN : π * barπ = N) :
    π * (-(t / N)) = -(t / barπ) := by
  rw [← hN]
  field_simp

end Coordinates

section Haar

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [LocallyCompactSpace K] [ContinuousConstSMul Kˣ K]

/-- Calibrate a local multiplicative unit through the volume of an additive
Haar test set, for example the integer ring in a local field. -/
theorem local_modulus_of_volume [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] [Measure.Regular μ]
    (u : Kˣ) (S : Set K) (r : ℝ≥0)
    (hzero : μ S ≠ 0) (hfinite : μ S ≠ ∞) (h : μ (u • S) = r * μ S) :
    distribHaarChar K u = r :=
  distribHaarChar_eq_of_measure_smul_eq_mul hzero hfinite h

/-- Pulling coordinate volume back along multiplication by `u` scales Haar
by the modulus of `u`. This is forward image volume on test sets. -/
theorem local_coordinate_volume [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] [Measure.Regular μ]
    (u : Kˣ) (S : Set K) :
    μ (u • S) = (distribHaarChar K u : ℝ≥0∞) * μ S :=
  (distribHaarChar_mul μ u S).symm

end Haar

section Semilocal

variable {V : Type*} {K : V → Type*} [∀ v, Field (K v)]
  [∀ v, TopologicalSpace (K v)] [∀ v, IsTopologicalAddGroup (K v)]
  [∀ v, LocallyCompactSpace (K v)] [∀ v, ContinuousConstSMul (K v)ˣ (K v)]

/-- Liu's additive modulus on the finite product of completions. -/
noncomputable def md (T : Finset V) (u : ∀ v, (K v)ˣ) : ℝ :=
  ∏ v ∈ T, (distribHaarChar (K v) (u v) : ℝ)

theorem md_pos (T : Finset V) (u : ∀ v, (K v)ˣ) : 0 < md T u :=
  Finset.prod_pos fun _ _ => NNReal.coe_pos.mpr distribHaarChar_pos

theorem md_one (T : Finset V) : md (K := K) T 1 = 1 := by
  simp [md]

theorem md_mul (T : Finset V) (u w : ∀ v, (K v)ˣ) :
    md T (u * w) = md T u * md T w := by
  simp only [md, Pi.mul_apply, map_mul, NNReal.coe_mul, Finset.prod_mul_distrib]

theorem md_inv (T : Finset V) (u : ∀ v, (K v)ˣ) :
    md T u⁻¹ = (md T u)⁻¹ := by
  calc
    _ = md T u⁻¹ * (md T u * (md T u)⁻¹) := by
      rw [mul_inv_cancel₀ (md_pos T u).ne', mul_one]
    _ = _ := by
      rw [← mul_assoc, ← md_mul, inv_mul_cancel, md_one, one_mul]

/-- Conjugation permutes the place factors. The local identity is between
Haar characters at conjugate completions, so it also covers split pairs. -/
theorem md_conjugate (T : Finset V) (σ : Equiv.Perm V)
    (hT : T.map σ.toEmbedding = T) (u barU : ∀ v, (K v)ˣ)
    (hlocal : ∀ v ∈ T,
      distribHaarChar (K v) (barU v) = distribHaarChar (K (σ v)) (u (σ v))) :
    md T barU = md T u := by
  change (∏ v ∈ T, (distribHaarChar (K v) (barU v) : ℝ)) =
    ∏ v ∈ T, (distribHaarChar (K v) (u v) : ℝ)
  calc
    _ = ∏ v ∈ T, (distribHaarChar (K (σ v)) (u (σ v)) : ℝ) :=
      Finset.prod_congr rfl fun v hv => by rw [hlocal v hv]
    _ = _ := by
      simpa only [Finset.prod_map, Equiv.toEmbedding_apply] using
        congrArg (fun R : Finset V => ∏ v ∈ R, (distribHaarChar (K v) (u v) : ℝ)) hT

/-- On the places over the completely split rational prime `N`, the
local modulus is `1/N`. At the other places in `T` it is one. -/
theorem md_rational_split (T S : Finset V) (hS : S ⊆ T)
    (n : ∀ v, (K v)ˣ) (N : ℝ) (f : ℕ) (hcard : S.card = 2 * f)
    (hsplit : ∀ v ∈ S, (distribHaarChar (K v) (n v) : ℝ) = N⁻¹)
    (hunit : ∀ v ∈ T, v ∉ S → distribHaarChar (K v) (n v) = 1) :
    md T n = (N⁻¹) ^ (2 * f) := by
  unfold md
  rw [← Finset.prod_subset hS (fun v hv hvs => by simp [hunit v hv hvs])]
  rw [Finset.prod_congr rfl hsplit, Finset.prod_const, hcard]

/-- The positive square root of the modulus of the rational norm gives the
terminal factor. The negative exponent `N^(-f)` is written `(N⁻¹)^f`. -/
theorem md_pi (T S : Finset V) (hS : S ⊆ T) (σ : Equiv.Perm V)
    (hT : T.map σ.toEmbedding = T) (π barπ : ∀ v, (K v)ˣ)
    (N : ℝ) (hN : 0 < N) (f : ℕ) (hcard : S.card = 2 * f)
    (hconj : ∀ v ∈ T,
      distribHaarChar (K v) (barπ v) = distribHaarChar (K (σ v)) (π (σ v)))
    (hsplit : ∀ v ∈ S, (distribHaarChar (K v) ((π * barπ) v) : ℝ) = N⁻¹)
    (hunit : ∀ v ∈ T, v ∉ S → distribHaarChar (K v) ((π * barπ) v) = 1) :
    md T π = (N⁻¹) ^ f := by
  have hbar := md_conjugate T σ hT π barπ hconj
  have hsquare := md_rational_split T S hS (π * barπ) N f hcard hsplit hunit
  rw [md_mul, hbar, mul_comm 2 f, pow_mul, pow_two] at hsquare
  have hpos := md_pos T π
  have htarget : 0 < (N⁻¹) ^ f := pow_pos (inv_pos.mpr hN) _
  nlinarith

/-- The determinant ratio of the marked basis change has modulus one. -/
theorem md_basis_ratio (T : Finset V) (π barπ : ∀ v, (K v)ˣ)
    (hbar : md T barπ = md T π) :
    md T (barπ * π⁻¹) = 1 := by
  rw [md_mul, md_inv, hbar, mul_inv_cancel₀ (ne_of_gt (md_pos T π))]

/-- The last-coordinate change has additive modulus `md(π)⁻¹`. -/
theorem md_last_coordinate (T : Finset V) (π barπ : ∀ v, (K v)ˣ)
    (hbar : md T barπ = md T π) :
    md T (-barπ⁻¹) = (md T π)⁻¹ := by
  have hneg : md (K := K) T (-1) = 1 := by
    have hsquare := md_mul T (-1 : ∀ v, (K v)ˣ) (-1)
    rw [neg_mul_neg, one_mul, md_one] at hsquare
    have hpos := md_pos T (-1 : ∀ v, (K v)ˣ)
    nlinarith
  rw [← neg_one_mul, md_mul, hneg, one_mul, md_inv, hbar]

end Semilocal

section Weighted

variable {X : Type*} [MeasurableSpace X]

/-- Integrating the weighted Gram function against the finite terminal
measure contributes exactly the last-coordinate modulus. -/
theorem weighted_integral_terminal (ν : Measure X) (Ψ : X → ℝ)
    (r : ℝ) (hr : 0 < r) :
    (∫ x, Ψ x ∂(ENNReal.ofReal r⁻¹ • ν)) = r⁻¹ * ∫ x, Ψ x ∂ν := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hr).le, smul_eq_mul]

/-- Liu's `Qt` uses the finite terminal measure. The same weighted test
against the source norm-fiber measure is `md(π) Qt = N^(-f) Qt`. -/
theorem source_integral_eq_terminal_factor (ν : Measure X) (Ψ : X → ℝ)
    (Qt r N : ℝ) (f : ℕ) (hr : 0 < r) (hmd : r = (N⁻¹) ^ f)
    (hQt : Qt = ∫ x, Ψ x ∂(ENNReal.ofReal r⁻¹ • ν)) :
    (∫ x, Ψ x ∂ν) = (N⁻¹) ^ f * Qt := by
  rw [hQt, weighted_integral_terminal ν Ψ r hr, ← hmd, ← mul_assoc,
    mul_inv_cancel₀ hr.ne', one_mul]

/-- A finite weighted orbital Gram expansion can be summed inside the integral.
Each term already includes the corresponding real Gram weight. -/
theorem source_integral_eq_weighted_densities {J : Type*}
    (ν : Measure X) (pairs : Finset J) (term : J → X → ℝ)
    (Ψ : X → ℝ) (r N : ℝ) (f : ℕ) (hr : 0 < r) (hmd : r = (N⁻¹) ^ f)
    (hterm : ∀ j ∈ pairs, Integrable (term j) ν)
    (hΨ : ∀ x, Ψ x = ∑ j ∈ pairs, term j x) :
    (∫ x, Ψ x ∂ν) = (N⁻¹) ^ f *
      ∑ j ∈ pairs, ∫ x, term j x ∂(ENNReal.ofReal r⁻¹ • ν) := by
  calc
    (∫ x, Ψ x ∂ν) = ∑ j ∈ pairs, ∫ x, term j x ∂ν := by
      rw [show Ψ = (fun x => ∑ j ∈ pairs, term j x) from funext hΨ]
      exact integral_finsetSum pairs hterm
    _ = (N⁻¹) ^ f * ∑ j ∈ pairs, ∫ x, term j x ∂(ENNReal.ofReal r⁻¹ • ν) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ =>
        source_integral_eq_terminal_factor ν (term j) _ r N f hr hmd rfl

end Weighted

end LiuTerminalModulus
