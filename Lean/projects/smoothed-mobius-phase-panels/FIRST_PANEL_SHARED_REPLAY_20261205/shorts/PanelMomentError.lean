module

public import PanelMomentPhase
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform propagation of row input errors to all 46 scaled coefficients. -/

@[expose] public section

open scoped Nat BigOperators

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

noncomputable section

def componentErr : ℝ := 2^18 / (dyadic : ℝ)

theorem dyadic_pos : (0 : ℝ) < dyadic := by norm_num [dyadic]

private theorem scaledLog_small {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 691008) :
    0 ≤ scaledLog n ∧ scaledLog n ≤ 6 := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl := Real.log_nonneg h1
  have h20 : Real.log n ≤ 20 := by
    apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le h1)).2
    have he : (2 : ℝ)^20 ≤ Real.exp 20 := by
      simpa [← Real.exp_nat_mul] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 20
    exact (show (n : ℝ) ≤ 691008 by exact_mod_cast hN).trans
      ((by norm_num : (691008 : ℝ) ≤ 2^20).trans he)
  norm_num [scaledLog, logN, Enclosure.sfrac_false_div]
  constructor <;> linarith

private theorem component_small {n : ℕ} (hn : 1 ≤ n) (r i : Bool) :
    |component r i n| ≤ 1 := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : 0 ≤ (ordinate r).re := by cases r <;> norm_num [ordinate, sigma, Enclosure.sfrac_false_div]
  have h : ‖(n : ℂ)^(-ordinate r)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le h1),
      Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  rw [component_eq_power n hn]
  cases i
  · exact (Complex.abs_re_le_norm _).trans h
  · exact (Complex.abs_im_le_norm _).trans h

private theorem power_small {x : ℝ} (hx : |x| ≤ 6) (k : ℕ) : |x^k| ≤ (6 : ℝ)^k := by
  rw [abs_pow]
  gcongr

private theorem power_difference {x y ε : ℝ} (hx : |x| ≤ 6) (hy : |y| ≤ 6)
    (hxy : |x - y| ≤ ε) (k : ℕ) :
    |x^k - y^k| ≤ (k : ℝ) * 6^k * ε := by
  have he : 0 ≤ ε := (abs_nonneg _).trans hxy
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1) - y^(k+1) = x * (x^k-y^k) + (x-y) * y^k by simp only [pow_succ]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ 6 * ((k : ℝ) * 6^k * ε) + ε * 6^k :=
        add_le_add (mul_le_mul hx ih (abs_nonneg _) (by norm_num))
          (mul_le_mul hxy (power_small hy k) (abs_nonneg _) he)
      _ ≤ _ := by
        push_cast
        rw [pow_succ]
        have h := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) k) he
        nlinarith

private theorem six_ratio (k : ℕ) : (6 : ℝ)^k / (k ! : ℝ) ≤ 729 := by
  have h := Real.pow_div_factorial_le_exp (x := (6 : ℝ)) (by norm_num) k
  apply h.trans
  rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 6).trans_eq (by norm_num)

def realMomentTerm (n : ℕ) (r i : Bool) (k : ℕ) : ℝ :=
  component r i n * scaledLog n^k / (k ! : ℝ)

/-- A dyadic row supplies all 46 real/imaginary coefficients of each centre. -/
theorem PhaseRow.Valid.term_error {row : PhaseRow} {n k : ℕ} (h : row.Valid n)
    (hn : 1 ≤ n) (hN : n ≤ 691008) (hk : k < 46) (r i : Bool) :
    |realMomentTerm n r i k -
      (((row.numerator r i : ℝ) / dyadic - 2) * ((row.ell : ℝ) / dyadic)^k / (k ! : ℝ))|
        ≤ componentErr := by
  let x := scaledLog n
  let y : ℝ := (row.ell : ℝ) / dyadic
  let u := component r i n
  let v : ℝ := (row.numerator r i : ℝ) / dyadic - 2
  let ε : ℝ := 2 / dyadic
  have hxy := h.log
  change |x - Enclosure.sfrac false row.ell dyadic| ≤ ε at hxy
  rw [Enclosure.sfrac_false_div] at hxy
  have huv : |u-v| ≤ ε := h.componentNear r i
  have hu : |u| ≤ 1 := component_small hn r i
  have hv : |v| ≤ 2 := by
    have hc : (row.numerator r i : ℝ) ≤ 4 * (dyadic : ℝ) := by
      exact_mod_cast h.numerator_small r i
    have h4 : (row.numerator r i : ℝ) / dyadic ≤ 4 :=
      (div_le_iff₀ dyadic_pos).2 hc
    have h0 : (0 : ℝ) ≤ (row.numerator r i : ℝ) / dyadic := by positivity
    exact abs_le.2 ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have hx : |x| ≤ 6 := by
    have hx' := scaledLog_small hn hN
    exact (abs_of_nonneg hx'.1).trans_le hx'.2
  have hy : |y| ≤ 6 := by
    have hc : (row.ell : ℝ) ≤ 6 * (dyadic : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true h.ell_small
    rw [abs_of_nonneg (by dsimp [y]; positivity)]
    exact (div_le_iff₀ dyadic_pos).2 hc
  have he : 0 ≤ ε := (abs_nonneg _).trans huv
  have hdiff : |u*x^k-v*y^k| ≤ (1 + 2*(k : ℝ)) * 6^k * ε := by
    rw [show u*x^k-v*y^k = (u-v)*x^k+v*(x^k-y^k) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul huv (power_small hx k) (abs_nonneg _) he)
      (mul_le_mul hv (power_difference hx hy hxy k) (abs_nonneg _) (by norm_num))).trans_eq ?_
    ring
  have hkR : (k : ℝ) ≤ 45 := by exact_mod_cast (show k ≤ 45 by omega)
  have hf : 0 < (k ! : ℝ) := by positivity
  change |u*x^k/(k ! : ℝ)-v*y^k/(k ! : ℝ)| ≤ componentErr
  rw [← sub_div, abs_div, abs_of_pos hf]
  calc
    _ ≤ ((1 + 2*(k : ℝ)) * 6^k * ε) / (k ! : ℝ) :=
      div_le_div_of_nonneg_right hdiff hf.le
    _ = ((1 + 2*(k : ℝ)) * ε) * ((6 : ℝ)^k / (k ! : ℝ)) := by ring
    _ ≤ (91 * ε) * 729 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) he)
        (six_ratio k) (by positivity) (by positivity)
    _ ≤ _ := by norm_num [ε, componentErr, dyadic]

end

end FVLT.PhaseAwarePanels.FirstPanel.SharedShorts
