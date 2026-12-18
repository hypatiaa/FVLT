import Mathlib

/-!
# Liu (arXiv:2611.38136v1) Proposition 39.1 & Section 41 Peak-Tail Injectivity Interface

Formalizes the analytic injectivity contraction and §39.1/§41.5.3 bridges from
`LIU_UNCHECKED_SECTIONS_AUDIT_20261204.md`:
- `peak_multiplier_le` / `peak_multiplier_lt_one` / `peak_reference_contradiction`:
  for `T > 10`, `2 (4T + 1) T^(-19) ≤ 10 / T^18 < 1`, forcing `A = 0`.
- `period_injective_of_peak_tail_bound`: injectivity of `P` from peak tail control on `ker P`.
- `prop39_1_nonvanishing_and_injectivity` & `three_measured_exchanges_assemble`:
  deduces `c'_ϑ ≠ 0` and injectivity of `u_{j,ϑ}` from `c'_ϑ • G*_ϑ (u x) = P x`.
- `sec41_5_3_gaussian_to_cp5_bridge` (`FLAG-A2`): `exp q * exp (-q * t_z) ≤ (t_z⁻¹)^q`.
- `sec39_1_consistent_k_action_cancels` (`FLAG-A1`): consistent kept-group `k`-action cancellation.

Scope boundary: establishes the structural injectivity, nonvanishing, and Gaussian-bridge
implications unconditionally; construction of the global adelic Schwartz peak vector and
reference coefficient `A > 0` on `ker P` remains an external global input.
-/

noncomputable section

namespace RHAssembly.LiuProp39Sec41

/-- For `T > 10`, `4T + 1 ≤ 5T`, so `2 * (4T + 1) * T⁻¹⁹ ≤ 10 / T¹⁸`. -/
theorem peak_multiplier_le {T : ℝ} (hT : 10 < T) :
    2 * (4 * T + 1) * (T ^ (19 : ℕ))⁻¹ ≤ 10 / T ^ (18 : ℕ) := by
  have hT_pos : 0 < T := by linarith
  have h4T1 : 4 * T + 1 ≤ 5 * T := by linarith
  have hpow19 : (0 : ℝ) < T ^ (19 : ℕ) := pow_pos hT_pos 19
  calc
    2 * (4 * T + 1) * (T ^ (19 : ℕ))⁻¹
      ≤ 2 * (5 * T) * (T ^ (19 : ℕ))⁻¹ := by
          gcongr
    _ = 10 * T / (T * T ^ (18 : ℕ)) := by
          rw [pow_succ', div_eq_mul_inv]
          ring
    _ = 10 / T ^ (18 : ℕ) := by
          field_simp [hT_pos.ne']

/-- For `T > 10`, `2 * (4T + 1) * T⁻¹⁹ < 1`. -/
theorem peak_multiplier_lt_one {T : ℝ} (hT : 10 < T) :
    2 * (4 * T + 1) * (T ^ (19 : ℕ))⁻¹ < 1 := by
  have hle := peak_multiplier_le hT
  have hT_pos : 0 < T := by linarith
  have hpow18_gt : (10 : ℝ) < T ^ (18 : ℕ) := by
    have h10 : (10 : ℝ) < T ^ (1 : ℕ) := by simpa using hT
    have hmono : T ^ (1 : ℕ) ≤ T ^ (18 : ℕ) := by
      exact pow_le_pow_right₀ (by linarith) (by decide : 1 ≤ 18)
    linarith
  have hdiv_lt : 10 / T ^ (18 : ℕ) < 1 := by
    rw [div_lt_one (pow_pos hT_pos 18)]
    exact hpow18_gt
  exact hle.trans_lt hdiv_lt

/-- Contradiction on a nonzero reference peak magnitude `A`: if `0 ≤ A`, `T > 10`, and
`A ≤ 2 * (4T + 1) * T⁻¹⁹ * A`, then `A = 0`. -/
theorem peak_reference_contradiction {A T : ℝ} (hA : 0 ≤ A) (hT : 10 < T)
    (hle : A ≤ 2 * (4 * T + 1) * (T ^ (19 : ℕ))⁻¹ * A) : A = 0 := by
  by_contra hne
  have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hne)
  have hlt : 2 * (4 * T + 1) * (T ^ (19 : ℕ))⁻¹ * A < 1 * A :=
    mul_lt_mul_of_pos_right (peak_multiplier_lt_one hT) hA_pos
  linarith

/-- If every nonzero vector `y ∈ ker P` produces a peak witness `(T > 10, A > 0)` satisfying
`A ≤ 2 (4T + 1) T⁻¹⁹ A`, then the period map `P` is injective (`§41.1.6`). -/
theorem period_injective_of_peak_tail_bound {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (P : E →ₗ[ℂ] F)
    (hpeak : ∀ y : E, y ∈ LinearMap.ker P → y ≠ 0 →
      ∃ T A : ℝ, 10 < T ∧ 0 < A ∧ A ≤ 2 * (4 * T + 1) * (T ^ (19 : ℕ))⁻¹ * A) :
    Function.Injective P := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  by_contra hne
  obtain ⟨T, A, hT, hA, hle⟩ := hpeak y hy hne
  have hzero := peak_reference_contradiction hA.le hT hle
  linarith

/-- **Proposition 39.1 Nonvanishing & Injectivity Deduction:**
Given `∀ x, c' • Gstar (u x) = P x` with `P` injective and a nonzero good source `x₀ ≠ 0`,
necessarily `c' ≠ 0` and `u` is injective. -/
theorem prop39_1_nonvanishing_and_injectivity {E H F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup H] [Module ℂ H] [AddCommGroup F] [Module ℂ F]
    (c' : ℂ) (Gstar : H →ₗ[ℂ] F) (u : E →ₗ[ℂ] H) (P : E →ₗ[ℂ] F)
    (hid : ∀ x : E, c' • Gstar (u x) = P x)
    (hP : Function.Injective P)
    (hsrc : ∃ x₀ : E, x₀ ≠ 0) :
    c' ≠ 0 ∧ Function.Injective u := by
  obtain ⟨x₀, hx₀⟩ := hsrc
  have hP0 : P x₀ ≠ 0 := by
    intro hzero
    apply hx₀
    apply hP
    rw [hzero, map_zero]
  have hc' : c' ≠ 0 := by
    intro hc
    apply hP0
    have h := hid x₀
    rw [hc, zero_smul] at h
    exact h.symm
  have hu : Function.Injective u := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply hP
    rw [map_zero, ← hid x, show u x = 0 from hx, map_zero, smul_zero]
  exact ⟨hc', hu⟩

/-- **Three-Exchange Descent Composition:**
Composing three sequential linear exchange operators `u₁ : E →ₗ[ℂ] H₁`, `u₂ : H₁ →ₗ[ℂ] H₂`,
`u₃ : H₂ →ₗ[ℂ] H₃` and adjoint map `Gstar : H₃ →ₗ[ℂ] F` satisfying the composed period
identity `c_tot • Gstar (u₃ (u₂ (u₁ x))) = P x` forces `c_tot ≠ 0` and injectivity of the
composite map `u₃ ∘ₗ u₂ ∘ₗ u₁` (as well as injectivity of the first step `u₁`). -/
theorem three_measured_exchanges_assemble {E H₁ H₂ H₃ F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup H₁] [Module ℂ H₁]
    [AddCommGroup H₂] [Module ℂ H₂] [AddCommGroup H₃] [Module ℂ H₃]
    [AddCommGroup F] [Module ℂ F]
    (c_tot : ℂ) (Gstar : H₃ →ₗ[ℂ] F)
    (u₁ : E →ₗ[ℂ] H₁) (u₂ : H₁ →ₗ[ℂ] H₂) (u₃ : H₂ →ₗ[ℂ] H₃)
    (P : E →ₗ[ℂ] F)
    (hid : ∀ x : E, c_tot • Gstar (u₃ (u₂ (u₁ x))) = P x)
    (hP : Function.Injective P)
    (hsrc : ∃ x₀ : E, x₀ ≠ 0) :
    c_tot ≠ 0 ∧ Function.Injective (u₃.comp (u₂.comp u₁)) ∧ Function.Injective u₁ := by
  have hcomp := prop39_1_nonvanishing_and_injectivity c_tot Gstar (u₃.comp (u₂.comp u₁)) P
    (fun x => hid x) hP hsrc
  have hu₁ : Function.Injective u₁ := by
    intro a b hab
    apply hcomp.2
    simp only [LinearMap.comp_apply, hab]
  exact ⟨hcomp.1, hcomp.2, hu₁⟩

/-- **FLAG-A2 (`§41.5.3 → (CP5)`, p. 498):**
Exact algebraic bridge `exp(q) * exp(-q * t_z) ≤ (t_z⁻¹)^q` for any `q : ℕ` and `0 < t_z`. -/
theorem sec41_5_3_gaussian_to_cp5_bridge (q : ℕ) {t_z : ℝ} (ht : 0 < t_z) :
    Real.exp (q : ℝ) * Real.exp (-((q : ℝ) * t_z)) ≤ t_z⁻¹ ^ q := by
  have h1 : t_z ≤ Real.exp (t_z - 1) := by
    linarith [Real.add_one_le_exp (t_z - 1)]
  have h2 : Real.exp (1 - t_z) ≤ t_z⁻¹ := by
    have hinv : (Real.exp (t_z - 1))⁻¹ ≤ t_z⁻¹ := inv_anti₀ ht h1
    rwa [← Real.exp_neg, show -(t_z - 1) = 1 - t_z by ring] at hinv
  have hpow : (Real.exp (1 - t_z)) ^ q ≤ t_z⁻¹ ^ q :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 q
  have hexp : Real.exp (q : ℝ) * Real.exp (-((q : ℝ) * t_z)) = (Real.exp (1 - t_z)) ^ q := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  exact hpow

/-- **FLAG-A1 (`§39.1`, p. 460):**
Under consistent kept-group `k`-action, both sides transform with the same nonvanishing
determinant factor `d_k⁻¹ ^ c`, canceling cleanly to preserve `κ * L = c_ν * S`. -/
theorem sec39_1_consistent_k_action_cancels {κ c_ν d_k L S : ℂ} {c : ℕ}
    (hd : d_k ≠ 0)
    (heq : κ * ((d_k⁻¹) ^ c * L) = c_ν * ((d_k⁻¹) ^ c * S)) :
    κ * L = c_ν * S := by
  have hfac : (d_k⁻¹) ^ c ≠ 0 := pow_ne_zero c (inv_ne_zero hd)
  have heq' : (d_k⁻¹) ^ c * (κ * L) = (d_k⁻¹) ^ c * (c_ν * S) := by
    calc
      (d_k⁻¹) ^ c * (κ * L) = κ * ((d_k⁻¹) ^ c * L) := by ring
      _ = c_ν * ((d_k⁻¹) ^ c * S) := heq
      _ = (d_k⁻¹) ^ c * (c_ν * S) := by ring
  exact mul_left_cancel₀ hfac heq'

end RHAssembly.LiuProp39Sec41
