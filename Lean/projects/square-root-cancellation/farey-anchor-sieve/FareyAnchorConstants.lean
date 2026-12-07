import FareyAnchorSummation
import Formalism.LFunctionBounds.LFunctionBoundsProofs.DivisorBound

namespace FareyAnchorSieve

noncomputable section

/-- The classical divisor-cardinality estimate in the form needed by the adapter. -/
theorem exists_divisorPowerBound (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ D * (n : ℝ)^δ := by
  obtain ⟨C, hC⟩ := Formalism.FX.divisor_weight_bound δ hδ
  refine ⟨max C 0, le_max_right _ _, fun n hn => ?_⟩
  exact (hC n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem divisorCard_le_at_scale {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hDiv : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ D * (n : ℝ)^δ)
    {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    (n.divisors.card : ℝ) ≤ D * (N : ℝ)^δ :=
  (hDiv n hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hN) hδ) hD)

def logLoss (δ : ℝ) : ℝ := 1 + 2^δ / δ

theorem logLoss_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ logLoss δ := by
  unfold logLoss
  positivity

theorem one_add_log_le_at_scale {δ : ℝ} (hδ : 0 < δ) {f N : ℕ}
    (hf : 0 < f) (hfN : f ≤ N) : 1 + Real.log f ≤ logLoss δ * (N : ℝ)^δ := by
  have hfR : 0 < (f : ℝ) := by exact_mod_cast hf
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (hf.trans_le hfN)
  have hlog : Real.log f ≤ ((2 : ℝ)^δ / δ) * (N : ℝ)^δ := by
    refine (Real.log_le_log hfR (by linarith)).trans ((log_twice_le_rpow hδ hfR).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow hfR.le (by exact_mod_cast hfN) hδ.le
  unfold logLoss
  rw [add_mul, one_mul]
  exact add_le_add (Real.one_le_rpow hN hδ.le) hlog

theorem close_anchor_exponent {ε D L K : ℝ} {N : ℕ} (hN : 0 < N) :
    let δ := ε / 9
    let B := D * (N : ℝ)^δ
    let W := L * (N : ℝ)^δ
    B^2 * (9 * B^4 * W^2) * (K * ((N : ℝ)^2 * (N : ℝ)^δ)) =
      (9 * D^6 * L^2 * K) * (N : ℝ)^(2 + ε) := by
  dsimp only
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpow : ((N : ℝ)^(ε/9))^9 = (N : ℝ)^ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNR.le]
    congr 1
    push_cast
    ring
  calc
    _ = (9 * D^6 * L^2 * K) * ((N : ℝ)^2 * ((N : ℝ)^(ε/9))^9) := by ring
    _ = _ := by rw [hpow, Real.rpow_add hNR, Real.rpow_ofNat]

end
end FareyAnchorSieve
