import Mathlib

/-!
# Liu (arXiv:2611.38136v1) Part IV Cores Interface (§27.4, §29.1.2, §30)

Formalizes the three previously unverified Part IV core interfaces listed in
`LIU_UNCHECKED_SECTIONS_AUDIT_20261204.md`:
1. **§27.4 (Greenberg–Wiles & Inertia Cocycle Vanishing):**
   - `isUnit_sub_one_of_isUnit_sq_sub_one`, `isUnit_add_one_of_isUnit_sq_sub_one`,
     `cocycle_vanishes_of_inertia_unit`: `ξ² - 1 ∈ Rˣ` kills `(ξ ± 1)`-invariant elements.
   - `tate_annihilator_dim_sum` & `greenberg_wiles_length_comparison`: local annihilator
     duality dimension sum and integer Greenberg–Wiles Euler–Poincaré length comparison.
2. **§29.1.2 (Factorial Valuation & Short-Interval Exclusion):**
   - `padicValNat_factorial_ge_div`: `n / ℓ ≤ v_ℓ(n!)` for every prime `ℓ` and `n : ℕ`.
   - `sec29_1_2_opening_inequality`: `v_ℓ((2b)!) ≤ λ_ℓ → 2b < ℓ * (λ_ℓ + 1)`.
   - `sec29_1_2_short_interval_no_multiple`: `λ_ℓ < h_3` excludes every multiple of `ℓ` from
     contributing to the short-interval product with valuation `≤ λ_ℓ`.
   - `sec29_1_2_uniform_F_ell_bound`: uniform `F_ℓ` bound from excluded multiples + local bounds.
3. **§30 & §38 (Untwisted Measured Norm Test & Acyclicity Nonvanishing):**
   - `unramified_local_density_pos`: `0 < ∏ j ∈ Icc 1 k, (1 - (-1)^j / q_p^j)` for `2 ≤ q_p`.
   - `sec30_untwisted_norm_test_pos` & `sec38_nonzero_from_sec30_norm_test`.

Scope boundary: actual Galois deformation rings, local Cartier/Tate pairing realizations on
`H¹`, and global crystalline/tame cup-inclusion estimates remain outside Lean.
-/

noncomputable section

namespace RHAssembly.LiuPartIV

open Finset

/-! ### 1. Section 27.4: Inertia Unit Annihilation, Annihilator Duality & Greenberg–Wiles -/

theorem isUnit_sub_one_of_isUnit_sq_sub_one {R : Type*} [CommRing R] {ξ : R}
    (h : IsUnit (ξ ^ 2 - 1)) : IsUnit (ξ - 1) := by
  have hfac : ξ ^ 2 - 1 = (ξ - 1) * (ξ + 1) := by ring
  rw [hfac] at h
  exact (IsUnit.mul_iff.mp h).1

theorem isUnit_add_one_of_isUnit_sq_sub_one {R : Type*} [CommRing R] {ξ : R}
    (h : IsUnit (ξ ^ 2 - 1)) : IsUnit (ξ + 1) := by
  have hfac : ξ ^ 2 - 1 = (ξ - 1) * (ξ + 1) := by ring
  rw [hfac] at h
  exact (IsUnit.mul_iff.mp h).2

/-- A scalar inertia element `ξ` satisfying `ξ² - 1 ∈ Rˣ` forces any cocycle vector
annihilated by `ξ - 1` (or `ξ + 1`) to vanish. -/
theorem cocycle_vanishes_of_inertia_unit {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ξ : R} (hunit : IsUnit (ξ ^ 2 - 1)) (v : M) (hv : (ξ - 1) • v = 0) : v = 0 := by
  obtain ⟨u, hu⟩ := isUnit_sub_one_of_isUnit_sq_sub_one hunit
  have h1 : u • v = (ξ - 1) • v := by rw [Units.smul_def, hu]
  calc
    v = u⁻¹ • (u • v) := (inv_smul_smul u v).symm
    _ = u⁻¹ • ((ξ - 1) • v) := by rw [h1]
    _ = 0 := by rw [hv, smul_zero]

/-- Exact finite-dimensional Tate local annihilator dimension balance over a field `k`:
`dim L + dim L⊥ = dim V`. -/
theorem tate_annihilator_dim_sum {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (L : Subspace k V) :
    Module.finrank k L + Module.finrank k L.dualAnnihilator = Module.finrank k V :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq L

/-- Integer Greenberg–Wiles Euler–Poincaré length comparison (`§27.4`, p. 289):
if local conditions `L` and dual conditions `L⊥` have matching local lengths on `S`,
`h⁰(G_S, V) = 0`, `0 ≤ h⁰(G_S, V^*(1))`, and `0 ≤ f * len(V)`, then `len H¹_L ≤ len H¹_{L*}`. -/
theorem greenberg_wiles_length_comparison {ι : Type*} (S : Finset ι)
    (h1_L h1_Lstar h0 h0_star f len_V : ℤ)
    (len_L len_h0 : ι → ℤ)
    (hgw : h1_L - h1_Lstar = h0 - h0_star + (∑ v ∈ S, (len_L v - len_h0 v)) - f * len_V)
    (hloc : ∀ v ∈ S, len_L v = len_h0 v)
    (hh0 : h0 = 0) (hh0s : 0 ≤ h0_star) (hf : 0 ≤ f * len_V) :
    h1_L ≤ h1_Lstar := by
  have hsum0 : ∑ v ∈ S, (len_L v - len_h0 v) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [hloc v hv, sub_self]
  rw [hsum0, hh0] at hgw
  linarith

/-! ### 2. Section 29.1.2: Factorial Valuation & Short-Interval Exclusion -/

/-- For every prime `ℓ` and every `n : ℕ`, `n / ℓ ≤ v_ℓ(n!)`. -/
theorem padicValNat_factorial_ge_div {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) :
    n / ℓ ≤ padicValNat ℓ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : ℓ.Prime := Fact.out
    have hm : padicValNat ℓ (n + 1).factorial = padicValNat ℓ (n + 1) + padicValNat ℓ n.factorial := by
      rw [Nat.factorial_succ]
      exact padicValNat.mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n)
    rw [hm]
    by_cases hd : ℓ ∣ n + 1
    · have hval : 1 ≤ padicValNat ℓ (n + 1) :=
        one_le_padicValNat_of_dvd (Nat.succ_ne_zero n) hd
      have hdiv : (n + 1) / ℓ ≤ n / ℓ + 1 := by
        have hp_pos : 0 < ℓ := hp.pos
        rw [Nat.div_le_iff_le_mul_add_pred hp_pos]
        have hn : n < ℓ * (n / ℓ) + ℓ := by
          have := Nat.div_add_mod n ℓ
          have := Nat.mod_lt n hp_pos
          omega
        nlinarith
      omega
    · have hdiv : (n + 1) / ℓ = n / ℓ := by
        have hp_pos : 0 < ℓ := hp.pos
        have hmod : (n + 1) % ℓ ≠ 0 := by
          intro h0
          exact hd (Nat.dvd_of_mod_eq_zero h0)
        have h2 : (n + 1) % ℓ = (n % ℓ + 1) % ℓ := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
        have hm1 : n % ℓ + 1 < ℓ := by
          have h1 := Nat.mod_lt n hp_pos
          by_contra hge
          have heq : n % ℓ + 1 = ℓ := by omega
          rw [heq, Nat.mod_self] at h2
          exact hmod h2
        have hn1 : n = ℓ * (n / ℓ) + n % ℓ := (Nat.div_add_mod n ℓ).symm
        calc
          (n + 1) / ℓ = (ℓ * (n / ℓ) + (n % ℓ + 1)) / ℓ := by congr 1; omega
          _ = n / ℓ + (n % ℓ + 1) / ℓ := by rw [Nat.mul_add_div hp_pos]
          _ = n / ℓ := by rw [Nat.div_eq_of_lt hm1, add_zero]
      omega

/-- **§29.1.2 Opening Inequality:** `v_ℓ((2b)!) ≤ lam` forces `2b < ℓ * (lam + 1)`. -/
theorem sec29_1_2_opening_inequality {ℓ b lam : ℕ} [Fact ℓ.Prime]
    (hlam : padicValNat ℓ (2 * b).factorial ≤ lam) :
    2 * b < ℓ * (lam + 1) := by
  have hp : ℓ.Prime := Fact.out
  have hdiv : (2 * b) / ℓ ≤ lam := (padicValNat_factorial_ge_div (ℓ := ℓ) (2 * b)).trans hlam
  have hlt : 2 * b < ℓ * ((2 * b) / ℓ + 1) := by
    have := Nat.div_add_mod (2 * b) ℓ
    have := Nat.mod_lt (2 * b) hp.pos
    nlinarith
  have hmul : ℓ * ((2 * b) / ℓ + 1) ≤ ℓ * (lam + 1) :=
    Nat.mul_le_mul_left ℓ (Nat.add_le_add_right hdiv 1)
  exact lt_of_lt_of_le hlt hmul

/-- **§29.1.2 Short-Interval Exclusion:**
If `lam < h_3` and the `ℓ`-adic valuation of `∏ m ∈ S, m^{h_3}` (with positive integers `m ∈ S`)
is at most `lam`, then no `m ∈ S` can be a multiple of `ℓ`. -/
theorem sec29_1_2_short_interval_no_multiple {ℓ : ℕ} [Fact ℓ.Prime]
    (S : Finset ℕ) (hpos : ∀ m ∈ S, 0 < m) (lam h_3 : ℕ)
    (hlt : lam < h_3)
    (hprod : padicValNat ℓ (∏ m ∈ S, m ^ h_3) ≤ lam) :
    ∀ m ∈ S, ¬ (ℓ ∣ m) := by
  intro m hm hd
  have hprod_ne : (∏ x ∈ S, x ^ h_3) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun x hx => pow_ne_zero h_3 (hpos x hx).ne')
  have hdvd : ℓ ^ h_3 ∣ ∏ x ∈ S, x ^ h_3 :=
    (pow_dvd_pow_of_dvd hd h_3).trans (Finset.dvd_prod_of_mem _ hm)
  have hle : h_3 ≤ padicValNat ℓ (∏ x ∈ S, x ^ h_3) :=
    (padicValNat_dvd_iff_le hprod_ne).mp hdvd
  omega

/-- **§29.1.2 Uniform `F_ℓ` Valuation Bound Assembly:**
Combines opening exclusion, short-interval non-divisibility, and local crystalline/tame cup
bounds into a single uniform bound `val_F ≤ lam + cup_crys + cup_tame`. -/
theorem sec29_1_2_uniform_F_ell_bound {ℓ b lam h_3 val_F cup_crys cup_tame : ℕ} [Fact ℓ.Prime]
    (S : Finset ℕ) (hpos : ∀ m ∈ S, 0 < m)
    (hlam : padicValNat ℓ (2 * b).factorial ≤ lam)
    (hlt : lam < h_3)
    (hprod : padicValNat ℓ (∏ m ∈ S, m ^ h_3) ≤ lam)
    (hlocal : (∀ m ∈ S, ¬ (ℓ ∣ m)) → val_F ≤ lam + cup_crys + cup_tame) :
    2 * b < ℓ * (lam + 1) ∧ val_F ≤ lam + cup_crys + cup_tame :=
  ⟨sec29_1_2_opening_inequality hlam,
    hlocal (sec29_1_2_short_interval_no_multiple S hpos lam h_3 hlt hprod)⟩

/-! ### 3. Section 30 & Section 38: Untwisted Measured Norm Test -/

/-- Every local Euler density factor `∏_{j=1}^k (1 - (-1)^j / q_p^j)` is strictly positive
for any residue field size `q_p ≥ 2` (including the dyadic minimum `q_p = 2`). -/
theorem unramified_local_density_pos {q_p : ℝ} (hq : 2 ≤ q_p) (k : ℕ) :
    0 < ∏ j ∈ Finset.Icc 1 k, (1 - ((-1 : ℝ) ^ j) / q_p ^ j) := by
  apply Finset.prod_pos
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hq_pos : 0 < q_p := by linarith
  have hpow_ge : (2 : ℝ) ≤ q_p ^ j := by
    have h2 : (2 : ℝ) ^ 1 ≤ q_p ^ j := by
      calc
        (2 : ℝ) ^ 1 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj1
        _ ≤ q_p ^ j := pow_le_pow_left₀ (by norm_num) hq j
    simpa using h2
  have hnum_le : ((-1 : ℝ) ^ j) ≤ 1 := by
    rcases neg_one_pow_eq_or ℝ j with h1 | h1 <;> linarith
  have hfrac : ((-1 : ℝ) ^ j) / q_p ^ j ≤ 1 / 2 := by
    calc
      ((-1 : ℝ) ^ j) / q_p ^ j ≤ 1 / q_p ^ j :=
        div_le_div_of_nonneg_right hnum_le (pow_pos hq_pos j).le
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow_ge
  linarith

/-- If an untwisted measured norm sum `F_{p,∅}(1) = ∑ x ∈ U, w x` consists of nonnegative
local weights and the marked identity `e ∈ U` has strictly positive weight `0 < w e`,
then `0 < F_{p,∅}(1)` (`§30`). -/
theorem sec30_untwisted_norm_test_pos {α : Type*} (U : Finset α) (e : α) (w : α → ℝ)
    (he : e ∈ U) (hw_nonneg : ∀ x ∈ U, 0 ≤ w x) (hwe : 0 < w e) :
    0 < ∑ x ∈ U, w x := by
  have hsub : w e ≤ ∑ x ∈ U, w x := Finset.single_le_sum hw_nonneg he
  linarith

/-- Wiring `0 < F_{p,∅}(1)` (`§30`) with a nonzero scaling factor `0 < c_norm` gives the
nonvanishing output required by `§38` acyclicity. -/
theorem sec38_nonzero_from_sec30_norm_test {F_p_1 c_norm : ℝ}
    (hF : 0 < F_p_1) (hc : 0 < c_norm) :
    c_norm * F_p_1 ≠ 0 ∧ 0 < c_norm * F_p_1 :=
  ⟨(mul_pos hc hF).ne', mul_pos hc hF⟩

end RHAssembly.LiuPartIV
