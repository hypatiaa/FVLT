import SparseTone
namespace ScaleTone

-- x = x* u^3. Normalize the minimum by the stationary height x*.
theorem stationary (u : ℝ) (hu : 0 < u) :
    5/2 ≤ u^3 + 3/(2*u^2) := by
  have h : 0 ≤ (u-1)^2 * (2*u^3+4*u^2+6*u+3) := by positivity
  field_simp
  nlinarith

theorem twoPrices (x p q m : ℝ)
    (h : x + 2*p ≥ m) (k : q ≥ p) :
    m ≤ x + p + q := by linarith

theorem smoothed (x p q b m : ℝ)
    (h : 2*x + 2*p ≥ m) (k : q ≥ p) :
    m-b ≤ x + p + q + max 0 (x-b) := by
  linarith [le_max_right (0:ℝ) (x-b)]

theorem separation (u v : ℝ) :
    2*|u| ≤ |u+v| + |u-v| := by
  have h := abs_add_le (u+v) (u-v)
  rw [show u+v+(u-v)=2*u by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact h

theorem firstCross (x y J : ℝ) (hx : 0 ≤ x) (hy : y ≤ 0)
    (h : |x-y| ≤ J) : |x| ≤ J := by
  rw [abs_of_nonneg hx]
  linarith [(abs_le.mp h).2]

theorem smallSample (f : ℕ → ℝ) (N : ℕ) (b J : ℝ)
    (hJ : 0 ≤ J)
    (jump : ∀ i < N, |f (i+1) - f i| ≤ J)
    (mean : |∑ i ∈ Finset.range (N+1), f i| ≤ (N+1:ℝ)*b) :
    ∃ i ≤ N, |f i| ≤ max b J := by
  by_contra! bad
  have far : ∀ i ≤ N, b < |f i| := fun i hi => lt_of_le_of_lt (le_max_left _ _) (bad i hi)
  have step : ∀ i < N, (0 < f (i+1) ↔ 0 < f i) := by
    intro i hi
    have z := lt_of_le_of_lt (le_max_right b J) (bad i hi.le)
    have a := abs_le.mp (jump i hi)
    rcases lt_abs.mp z with h|h
    · constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith
  have same : ∀ i ≤ N, (0 < f i ↔ 0 < f 0) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => exact (step i hi).trans (ih (by omega))
  have sumgt (g : ℕ → ℝ) (h : ∀ i ≤ N, b < g i) :
      (N+1:ℝ)*b < ∑ i ∈ Finset.range (N+1), g i := by
    have t := Finset.sum_lt_sum_of_nonempty (s := Finset.range (N+1))
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
      (f := fun _ => b) (g := g) (fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    simpa using t
  by_cases h : 0 < f 0
  · have t := sumgt f (fun i hi => by simpa [abs_of_pos ((same i hi).mpr h)] using far i hi)
    exact (not_lt.mpr (abs_le.mp mean).2) t
  · have t := sumgt (fun i => -f i) (fun i hi => by
      simpa [abs_of_nonpos (le_of_not_gt (fun a => h ((same i hi).mp a)))] using far i hi)
    rw [Finset.sum_neg_distrib] at t
    linarith [(abs_le.mp mean).1]
theorem thresholds :
    (32220/100000 : ℚ)^5 < (5/2)^5 * (4/3)^3 * (5/3) / (480718/10000)^3 ∧
    (42515/100000 : ℚ)^5 < 5^5 * (2/3)^3 * (5/3) / (480718/10000)^3 := by
  norm_num

end ScaleTone
#print axioms ScaleTone.thresholds
#print axioms ScaleTone.stationary
#print axioms ScaleTone.twoPrices
#print axioms ScaleTone.smoothed
#print axioms ScaleTone.separation
#print axioms ScaleTone.firstCross
#print axioms ScaleTone.smallSample
