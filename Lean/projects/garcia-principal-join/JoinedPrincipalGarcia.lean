import PrincipalBand
import GarciaPrimeTorusBridge

/-! The principal automorphic window and the rational García/prime-torus
bridge in a single Lean environment. The independent high-pair estimate
is absent from the hypotheses. -/

noncomputable section

open Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

namespace FVLT.JoinedPrincipalGarcia

open AlpogeSlotExperiment
open Ratioque.CrystalBridge

private theorem modOne_coeff (n : ℕ) :
    twistedCoeff (1 : DirichletCharacter ℂ 1) n = (ArithmeticFunction.moebius n : ℂ) := by
  have h : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp [twistedCoeff, h]

private theorem mertens_eq_pinned (x : ℝ) :
    mertens x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ) := by
  simp [mertens, twistedMertens, modOne_coeff]

/-- Specialization of the ERH statement to `ℚ`, supplied by the principal window. -/
theorem erh_at_rat_from_window : Slot01.ERHAtRat := by
  apply Slot01.erh_at_rat_iff_mertens.mpr
  intro ε hε
  have h := FVLT.AutomorphicTransfer.mertens_cancellation_from_principal_window ε hε
  change mertens =O[atTop] (fun x : ℝ => x ^ (1 / 2 + ε)) at h
  rw [funext mertens_eq_pinned] at h
  exact h

/-- The pinned shell-6 norm estimate, with the analytic input supplied inside Lean. -/
theorem shell6_from_window :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ X : ℕ, 1 ≤ X → ∫ θ, ‖StatementPins.poly 6 X θ‖ ^ 2 ∂StatementPins.nu ≤
        C * (X : ℝ) ^ (1 + δ) :=
  GarciaPrimeTorusBridge.erh_at_rat_iff_prime_torus_shell6.mp erh_at_rat_from_window

private theorem V_nat_eq_atlas (N : ℕ) : V (N : ℝ) = (AtlasPairs.bandSum N : ℂ) := by
  unfold V twistedV AtlasPairs.bandSum
  rw [← AtlasPairs.denominatorBand_eq_floor]
  push_cast
  simp only [modOne_coeff]

/-- Every positive integer cutoff, including the finite range below the Big-O threshold. -/
theorem atlas_band_from_window :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → |AtlasPairs.bandSum N| ≤ C * (N : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  have h := FVLT.AutomorphicTransfer.principal_band_cancellation ε hε
  change V =O[atTop] (fun x : ℝ => x ^ (1 / 2 + ε)) at h
  have hn := h.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  obtain ⟨C, hC⟩ := isBigO_iff.mp hn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  let A : ℝ := ∑ n ∈ Finset.range N₀, |AtlasPairs.bandSum n|
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨max C 0 + A, add_nonneg (le_max_right _ _) hA, ?_⟩
  intro N hN
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 1 ≤ (N : ℝ) ^ (1 / 2 + ε) := Real.one_le_rpow hNreal (by positivity)
  by_cases hlarge : N₀ ≤ N
  · have hbound := hN₀ N hlarge
    change ‖V (N : ℝ)‖ ≤ C * ‖(N : ℝ) ^ (1 / 2 + ε)‖ at hbound
    rw [V_nat_eq_atlas, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (zero_le_one.trans hp)] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0])
      (zero_le_one.trans hp))
  · have hain : |AtlasPairs.bandSum N| ≤ A := Finset.single_le_sum
      (fun n _ => abs_nonneg (AtlasPairs.bandSum n)) (Finset.mem_range.mpr (lt_of_not_ge hlarge))
    calc
      |AtlasPairs.bandSum N| ≤ A := hain
      _ ≤ max C 0 + A := by linarith [le_max_right C 0]
      _ ≤ (max C 0 + A) * (N : ℝ) ^ (1 / 2 + ε) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
          (add_nonneg (le_max_right C 0) hA)

/-- Signed prime-cofactor cancellation via the principal window and Abel equivalence. -/
theorem signed_cofactor_from_window : PrimeConvolutionStage2.SignedCofactorCancellation :=
  GarciaPrimeTorusBridge.garcia_band_cancellation_iff_signed_cofactor.mp atlas_band_from_window

/-- The same analytic input closes the signed larger-ratio residual on this track. -/
theorem large_ratio_from_window {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let Y := Nat.nthRoot 3 N
      |(∑ z ∈ AtlasPairs.highPairs N Y, AtlasPairs.pairWeight z) +
          (N : ℝ) * AtlasPairs.pairCoefficient Y| ≤ C * (N : ℝ) ^ (1 + ε) := by
  obtain ⟨K, _, hK⟩ := atlas_band_from_window (ε / 2) (by positivity)
  exact AtlasPairs.cube_root_balance_of_band hε (fun N hN => hK N (by omega))

/-- Audit the five exported proof terms together to share their imports in the traversal. -/
private theorem audit_endpoints : ∃ P : Prop, P :=
  ⟨_, And.intro (And.intro erh_at_rat_from_window shell6_from_window)
    (And.intro atlas_band_from_window
      (And.intro signed_cofactor_from_window (fun ε => @large_ratio_from_window ε)))⟩

#print axioms audit_endpoints

end FVLT.JoinedPrincipalGarcia
