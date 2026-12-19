import Doubling
noncomputable section
namespace SignedCut.Scales.Sieve.Gram.Doubling

/-- R is the residual norm product. The certificate pays R minus the
signed residual product above the true inner product. -/
theorem exact_cost (n : ℕ) (a m p q : ℕ → ℝ)
    (ha : dot n (remVec a p) q = 0) (hm : dot n p (remVec m q) = 0) :
    dot n p q + Real.sqrt (loss n a p * loss n m q) ≤ energy n a / 8 ↔
    Real.sqrt (loss n a p * loss n m q) - dot n (remVec a p) (remVec m q)
      ≤ energy n a / 8 - dot n a m := by
  rw [← rem_dot n a m p q ha hm]
  constructor <;> intro h <;> linarith only [h]

theorem paid_cost_nonneg (n : ℕ) (a m p q : ℕ → ℝ)
    (ha : dot n (remVec a p) q = 0) (hm : dot n p (remVec m q) = 0) :
    0 ≤ Real.sqrt (loss n a p * loss n m q) - dot n (remVec a p) (remVec m q) := by
  rw [← rem_dot n a m p q ha hm]
  have h := Real.sqrt_le_sqrt (projected_bound n a m p q ha hm)
  rw [Real.sqrt_sq_eq_abs] at h
  exact sub_nonneg.mpr ((le_abs_self _).trans h)

/-- A shorter prefix puts a floor on every later residual product.
No orthogonality hypothesis is needed for this obstruction. -/
theorem blocked (f g k : ℕ → ℝ) (u v : ℕ → ℕ → ℝ)
    (hu : ∀ n, Best n f k (u n)) (hv : ∀ n, Best n g k (v n))
    {m n : ℕ} (hm : m ≤ n)
    (h : (margin n f (u n) (v n))^2 < loss m f (u m)*loss m g (v m)) :
    energy n f / 8 < dot n (u n) (v n) + Real.sqrt (loss n f (u n)*loss n g (v n)) := by
  have ht := h.trans_le (product_floor f g k u v hu hv hm)
  have hs := Real.sqrt_lt_sqrt (sq_nonneg _) ht
  rw [Real.sqrt_sq_eq_abs] at hs
  have hl := (le_abs_self _).trans_lt hs
  unfold margin at hl
  linarith only [hl]

/-- Input bounds on normalized rows are checked separately by interval arithmetic. -/
theorem witness519 (s14 p14 r14 s15 p15 r15 : ℝ)
    (a : s14 ≤ -1) (b : p14 ≤ -1) (c : r14 ≤ 17/100)
    (d : s15 ≤ -6/100) (e : 9/100 ≤ p15) (f : 19/100 ≤ r15) :
    s14 ≤ 1/8 ∧ p14+r14 ≤ 1/8 ∧ s15 ≤ 1/8 ∧ 1/8 < p15+r15 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
end SignedCut.Scales.Sieve.Gram.Doubling
