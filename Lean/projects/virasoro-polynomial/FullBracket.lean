import VacuumOperators
import Mathlib.Tactic.Module

/-! Uniqueness of the polynomial Virasoro bracket from one-oscillator relations. -/

noncomputable section
open MvPolynomial
namespace FVLT.VacuumOperators

/-- The defect after removing the Witt term, before fixing the central scalar. -/
def bracketDefect (L : ℤ → Fock →ₗ[ℚ] Fock) (m n : ℤ) : Fock →ₗ[ℚ] Fock :=
  (L m).comp (L n) - (L n).comp (L m) - ((m : ℚ) - n) • L (m+n)

private theorem defect_osc (L : ℤ → Fock →ₗ[ℚ] Fock)
    (h : ∀ m k v, L m (oscillator k v) - oscillator k (L m v) =
      (-(k : ℚ)) • oscillator (m+k) v) (m n k : ℤ) (v : Fock) :
    bracketDefect L m n (oscillator k v) = oscillator k (bracketDefect L m n v) := by
  have move (u j : ℤ) (w : Fock) : L u (oscillator j w) =
      (-(j : ℚ)) • oscillator (u+j) w + oscillator j (L u w) :=
    sub_eq_iff_eq_add.mp (h u j w)
  simp only [bracketDefect, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, move, map_add, map_smul, map_sub]
  simp only [Int.cast_add, add_assoc, add_left_comm n m k]
  module

private theorem scalar_of_derivatives (v : Fock) (h : ∀ j, pderiv j v = 0) :
    v = C (constantCoeff v) := by
  classical
  ext d
  by_cases hd : d = 0
  · simp [hd, constantCoeff_eq]
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! hn
    apply hd
    ext j
    simp [hn]
  let t := d - Finsupp.single j 1
  have hle : Finsupp.single j 1 ≤ d := by
    intro i
    by_cases hi : i = j
    · subst i
      simp [Nat.one_le_iff_ne_zero.mpr hj]
    · simp [Ne.symm hi]
  have he : t + Finsupp.single j 1 = d := tsub_add_cancel_of_le hle
  have hc := congrArg (fun p : Fock => p.coeff t) (h j)
  change (pderiv j v).coeff t = (0 : Fock).coeff t at hc
  rw [coeff_pderiv, he] at hc
  change v.coeff d * ((t j : ℚ) + 1) = 0 at hc
  rw [coeff_C_of_ne_zero hd]
  exact (mul_eq_zero.mp hc).resolve_right (by positivity)

/-- A linear map commuting with the full oscillator family and both spectator operators
is the scalar given by its vacuum expectation. -/
theorem scalar_of_oscillator_commutation (D : Fock →ₗ[ℚ] Fock)
    (ha : ∀ k v, D (oscillator k v) = oscillator k (D v))
    (hX : ∀ v, D (create 0 v) = create 0 (D v))
    (hd : ∀ v, D (pderiv 0 v) = pderiv 0 (D v)) (v : Fock) :
    D v = constantCoeff (D 1) • v := by
  have vac : D 1 = C (constantCoeff (D 1)) := by
    apply scalar_of_derivatives
    intro j
    rcases j with _ | j
    · simpa using (hd 1).symm
    · have h := ha ((j+1 : ℕ) : ℤ) 1
      rw [oscillator_pos _ (by omega)] at h
      simp [annihilate_apply] at h
      exact (smul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hmul (j : ℕ) (w : Fock) : D (w * X j) = D w * X j := by
    rw [mul_comm w, mul_comm (D w)]
    rcases j with _ | j
    · exact hX w
    · have h := ha (-((j+1 : ℕ) : ℤ)) w
      rwa [oscillator_neg _ (by omega)] at h
  induction v using MvPolynomial.induction_on with
  | C a =>
    rw [show (C a : Fock) = a • (1 : Fock) by simp [smul_eq_C_mul], map_smul, vac]
    simp [smul_eq_C_mul, mul_comm]
  | add u v hu hv => simp [hu, hv, smul_add]
  | mul_X w j hw => rw [hmul, hw, smul_mul_assoc]

/-- The all-state bracket once the mode-to-oscillator relations and vacuum readout
are given for the same polynomial action. -/
theorem polynomial_bracket_of_oscillators (L : ℤ → Fock →ₗ[ℚ] Fock)
    (ho : ∀ m k v, L m (oscillator k v) - oscillator k (L m v) =
      (-(k : ℚ)) • oscillator (m+k) v)
    (hX : ∀ m v, L m (create 0 v) = create 0 (L m v))
    (hd : ∀ m v, L m (pderiv 0 v) = pderiv 0 (L m v))
    (m n : ℤ) (c : ℚ) (hc : constantCoeff (bracketDefect L m n 1) = c) (v : Fock) :
    L m (L n v) - L n (L m v) = ((m : ℚ) - n) • L (m+n) v + c • v := by
  have hDX (w : Fock) : bracketDefect L m n (create 0 w) =
      create 0 (bracketDefect L m n w) := by
    simp only [bracketDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      hX, map_sub, map_smul]
  have hDd (w : Fock) : bracketDefect L m n (pderiv 0 w) =
      pderiv 0 (bracketDefect L m n w) := by
    simp only [bracketDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      hd, map_sub, Derivation.map_smul]
  have h := scalar_of_oscillator_commutation _ (defect_osc L ho m n) hDX hDd v
  rw [hc] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end FVLT.VacuumOperators
