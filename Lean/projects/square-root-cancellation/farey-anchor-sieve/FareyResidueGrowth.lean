import FareyResidueWeight
import FareyAnchorSummation

namespace FareyAnchorSieve

noncomputable section

/-- Uniform inverse-conductor weight after extracting the two divisor losses. -/
theorem norm_lift_weight_sq_le {f h : ℕ} [NeZero f] [NeZero (f*h)]
    (hf : 1 < f) (hh : 0 < h) (ξ : DirichletCharacter ℂ f) (hξ : ξ.IsPrimitive)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hdiv : (h.divisors.card : ℝ) ≤ B) (htot : ((f*h).divisors.card : ℝ) ≤ B)
    (hlog : 1 + Real.log f ≤ L) :
    ‖FareyComposite.characterWeight (ξ.changeLevel (dvd_mul_right f h))‖ ^ 2 ≤
      9 * B^4 * L^2 / ((f : ℝ) * (h : ℝ)^2) := by
  have hfR : 0 < (f : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hf)
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hr : 0 < f*h := Nat.mul_pos (Nat.zero_lt_of_lt hf) hh
  have hrR : 0 < ((f*h : ℕ) : ℝ) := by exact_mod_cast hr
  have htR : 0 < ((f*h).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  have hlog₀ : 0 ≤ 1 + Real.log f := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ f by exact_mod_cast hf.le)
    linarith
  have hrec : 1 / ((f*h).totient : ℝ) ≤ B / ((f*h : ℕ) : ℝ) := by
    apply (le_div_iff₀ hrR).mpr
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using (totient_ratio_le_divisors hr).trans htot
  have hw : ‖FareyComposite.characterWeight (ξ.changeLevel (dvd_mul_right f h))‖ ≤
      (3 * B^2 * L * Real.sqrt f) / ((f : ℝ) * (h : ℝ)) := by
    refine (norm_lift_weight_le hf hh ξ hξ).trans ?_
    have hprod : 3 * (h.divisors.card : ℝ) * (Real.sqrt f * (1 + Real.log f)) ≤
        3 * B * (Real.sqrt f * L) := by gcongr
    calc
      _ = (3 * (h.divisors.card : ℝ) * (Real.sqrt f * (1 + Real.log f))) *
          (1 / ((f*h).totient : ℝ)) := by ring
      _ ≤ (3 * B * (Real.sqrt f * L)) * (B / ((f*h : ℕ) : ℝ)) :=
        mul_le_mul hprod hrec (by positivity) (by positivity)
      _ = _ := by push_cast; ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans (le_of_eq ?_)
  have hnum : (3 * B^2 * L * Real.sqrt f)^2 = 9 * B^4 * L^2 * (f : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hfR.le]
    ring
  rw [div_pow, hnum, mul_pow]
  field_simp

end
end FareyAnchorSieve
