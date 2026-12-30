import MixedShift

namespace RankTail
open Filter Topology

theorem rank (k x B : ℝ)
    (h : ∀ t : ℝ, 0 < t → t < x → k*t^2 ≤ B) :
    k*(max x 0)^2 ≤ max B 0 := by
  rcases le_or_gt x 0 with hx|hx
  · rw [max_eq_right hx]
    simp
  rw [max_eq_left hx.le]
  have hh : k*x^2 ≤ B := by
    by_contra! bad
    have ht := (show Continuous (fun t : ℝ => k*t^2) by fun_prop).continuousAt
      (x := x)
    have ev : ∀ᶠ t in nhdsWithin x (Set.Iio x), B < k*t^2 :=
      (ht.continuousWithinAt).eventually (lt_mem_nhds bad)
    have ep : ∀ᶠ t in nhdsWithin x (Set.Iio x), 0 < t :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds hx)
    obtain ⟨t, a, b, c⟩ := (ev.and (ep.and self_mem_nhdsWithin)).exists
    exact (h t b c).not_gt a
  exact hh.trans (le_max_left _ _)

theorem step (k x A : ℝ) (hk : 0 ≤ k) (ha : 0 ≤ A)
    (h : (k+1)*x^2 ≤ A) :
    x ≤ 2*Real.sqrt A*(Real.sqrt (k+1)-Real.sqrt k) := by
  have hp : 0 < k+1 := by linarith
  have h1 := Real.sq_sqrt hp.le
  have h2 := Real.sq_sqrt hk
  have h3 := Real.sq_sqrt ha
  have t : x*Real.sqrt (k+1) ≤ Real.sqrt A := by
    have u : (x*Real.sqrt (k+1))^2 ≤ (Real.sqrt A)^2 := by
      rw [mul_pow, h1, h3, mul_comm]
      exact h
    nlinarith [Real.sqrt_nonneg A]
  have cmp := Real.sqrt_le_sqrt (show k ≤ k+1 by linarith)
  have c : x*(Real.sqrt (k+1)+Real.sqrt k) ≤ 2*Real.sqrt A := by
    rcases le_total 0 x with hx|hx
    · nlinarith
    · nlinarith [Real.sqrt_nonneg k, Real.sqrt_nonneg A]
  have r := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr cmp)
  have fact : (Real.sqrt (k+1)+Real.sqrt k)*(Real.sqrt (k+1)-Real.sqrt k) = 1 := by
    nlinarith
  rw [mul_assoc x, fact, mul_one] at r
  exact r

theorem total (s : ℕ) (x : ℕ → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (h : ∀ i < s, ((i:ℝ)+1)*(x i)^2 ≤ A) :
    ∑ i ∈ Finset.range s, x i ≤ 2*Real.sqrt A*Real.sqrt s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have b := ih (fun i hi => h i (by omega))
    have t := step s (x s) A (by positivity) ha (h s (by omega))
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

theorem mass (s : ℕ) (x : ℕ → ℝ) (A b : ℝ) (ha : 0 ≤ A)
    (h : ∀ i < s, ((i:ℝ)+1)*(max (x i-b) 0)^2 ≤ A) :
    ∑ i ∈ Finset.range s, x i ≤ s*b + 2*Real.sqrt A*Real.sqrt s := by
  have t := total s (fun i => max (x i-b) 0) A ha h
  calc
    _ ≤ ∑ i ∈ Finset.range s, (b + max (x i-b) 0) := by
      apply Finset.sum_le_sum
      intro i _
      linarith [le_max_left (x i-b) 0]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add le_rfl t

theorem transfer (s : ℕ) (x : ℕ → ℝ) (A b T E : ℝ) (ha : 0 ≤ A)
    (h : ∀ i < s, ∀ t : ℝ, 0 < t → t < x i-b → ((i:ℝ)+1)*t^2 ≤ A)
    (ht : |T| ≤ 8*(∑ i ∈ Finset.range s, x i)+E) :
    |T| ≤ 8*(s*b + 2*Real.sqrt A*Real.sqrt s)+E := by
  apply ht.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mass s x A b ha
  intro i hi
  simpa only [max_eq_left ha] using rank _ _ _ (h i hi)

end RankTail
#print axioms RankTail.rank
#print axioms RankTail.step
#print axioms RankTail.total
#print axioms RankTail.mass
#print axioms RankTail.transfer
