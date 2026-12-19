import ChainGram
noncomputable section
namespace SignedCut.Scales.Sieve.Gram

theorem direct_comparison (n : ℕ) (a m k : ℕ → ℝ) :
    dot n a k * dot n m k + Real.sqrt (det n a k * det n m k) ≤
      dot n k k * Real.sqrt (dot n a a * dot n m m) := by
  have pos (v : ℕ → ℝ) : 0 ≤ dot n v v := by
    unfold dot
    apply Finset.sum_nonneg
    intro i _
    exact mul_self_nonneg _
  have hd (v : ℕ → ℝ) : 0 ≤ det n v k := by
    unfold det
    apply sub_nonneg.mpr
    simpa only [dot, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) v k
  have hp := pos k
  have he := mul_nonneg (pos a) (pos m)
  rw [Real.sqrt_mul (hd a)]
  apply le_of_sq_le_sq _ (by positivity)
  have hh := sq_nonneg (dot n a k * Real.sqrt (det n m k) -
                         dot n m k * Real.sqrt (det n a k))
  rw [mul_pow, Real.sq_sqrt he]
  have e : (dot n a k * dot n m k + Real.sqrt (det n a k) * Real.sqrt (det n m k))^2 +
      (dot n a k * Real.sqrt (det n m k) - dot n m k * Real.sqrt (det n a k))^2 =
      ((dot n a k)^2 + (Real.sqrt (det n a k))^2) *
      ((dot n m k)^2 + (Real.sqrt (det n m k))^2) := by ring
  rw [Real.sq_sqrt (hd a),Real.sq_sqrt (hd m)] at e
  apply le_trans (le_add_of_nonneg_right hh)
  rw [e]
  unfold det
  exact le_of_eq (by ring)

end SignedCut.Scales.Sieve.Gram
