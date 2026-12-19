import Scale
namespace AtlasPairs
noncomputable section

/-- Uniform in both indices. The margin may decay as the height grows. -/
theorem moving_error {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ n y : ℕ, 2*y ≤ n →
      (y:ℝ)^(3+4*t) ≤ n → |defect n y| * (y:ℝ)^t ≤ A*n := by
  obtain ⟨A,hA,h⟩ := height_error ht
  refine ⟨A,hA,?_⟩
  intro n y hy hg
  have he : |defect n y| ≤ A*Real.sqrt n*(y:ℝ)^(3/2+t:ℝ) := by
    unfold defect lowMass
    change |(∑ z ∈ actualPairs n y, 2*(ArithmeticFunction.moebius z.1:ℝ)*(ArithmeticFunction.moebius z.2:ℝ)) - _| ≤ _
    rw [actual_reindex]
    exact h n y (by exact_mod_cast hy)
  have hpow : (y:ℝ)^(3/2+t:ℝ) * (y:ℝ)^t ≤ Real.sqrt n := by
    rw [← Real.rpow_add_of_nonneg (by positivity) (by positivity) ht.le]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← Real.rpow_mul_natCast (by positivity)]
    push_cast
    convert hg using 2
    ring
  calc
    _ ≤ A*Real.sqrt n*(y:ℝ)^(3/2+t:ℝ)*(y:ℝ)^t :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ A*Real.sqrt n*Real.sqrt n := by
      rw [mul_assoc (A * _)]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (by positivity)]

theorem moving_reversal {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ n y : ℕ, 2*y ≤ n → 0 < y →
      (y:ℝ)^(3+4*t) ≤ n →
      (pairCoefficient y + 1/6) * (y:ℝ)^t < -(A+4) →
      ∀ l : Ledger n y, Exceptions l → 0 < crossingNet l := by
  obtain ⟨A,hA,h⟩ := moving_error ht
  refine ⟨A,hA,?_⟩
  intro n y hy hp hg hc l ex
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw : (y:ℝ)^t ≤ n := by
    apply le_trans _ hg
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by linarith)
  apply force_positive ex (err := |defect n y|) le_rfl
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ (y:ℝ)^t by positivity)
  linarith [mul_lt_mul_of_pos_left hc hn,h n y hy hg]

/-- The unknown band square disappears in a difference at two heights. -/
theorem moving_shell {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ n a b : ℕ, a ≤ b → 2*b ≤ n →
      (b:ℝ)^(3+4*t) ≤ n →
      |corrected n b - corrected n a| * (a:ℝ)^t ≤ K*n := by
  obtain ⟨A,hA,h⟩ := moving_error ht
  refine ⟨2*A,by positivity,?_⟩
  intro n a b hab hb hg
  have hr : (a:ℝ) ≤ b := by exact_mod_cast hab
  have ha := h n a (by omega) ((Real.rpow_le_rpow (by positivity) hr (by positivity)).trans hg)
  have hbb := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr ht.le)
    (abs_nonneg (defect n b))).trans (h n b hb hg)
  rw [split_scale,split_scale,sub_sub_sub_cancel_left]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : (0:ℝ) ≤ (a:ℝ)^t)).trans
  rw [add_mul]
  linarith

/-- A numerical lower enclosure at a bad height suffices to reject the old test. -/
theorem checkpoint93335
    (h : -(273689:ℝ)/1000000 ≤ (Real.pi^2/6)*pairCoefficient 93335) :
    -(1:ℝ)/6 < pairCoefficient 93335 := by
  have hp : (3141:ℝ)/1000 < Real.pi := by linarith [Real.pi_gt_d4]
  by_contra! hh
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg Real.pi)]

/-- If an external predictor has a certified one-sided error, budget it explicitly. -/
theorem predicted_reversal {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ n y : ℕ, 2*y ≤ n → 0 < y →
      (y:ℝ)^(3+4*t) ≤ n → ∀ p r : ℝ,
      pairCoefficient y - p ≤ r →
      (p+r+1/6)*(y:ℝ)^t < -(A+4) →
      ∀ l : Ledger n y, Exceptions l → 0 < crossingNet l := by
  obtain ⟨A,hA,h⟩ := moving_reversal ht
  refine ⟨A,hA,?_⟩
  intro n y hy hp hg p r he hb
  exact h n y hy hp hg (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by linarith : pairCoefficient y + 1/6 ≤ p+r+1/6) (by positivity)) hb)

end
end AtlasPairs
