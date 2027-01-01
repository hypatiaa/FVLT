import Mathlib
open Finset
namespace PairCut

theorem triple (H p q r : ℝ) (h : 1 ≤ H)
    (a : H^3 < p^8) (b : H^3 < q^8) (c : H^3 < r^8)
    (k : 0 ≤ p*q*r) : H < p*q*r := by
  by_contra! le
  have hp : 0 < H := by linarith
  have t : H^9 < (p*q*r)^8 := by
    rw [show H^9 = H^3*H^3*H^3 by ring, mul_pow, mul_pow]
    gcongr
  exact (not_lt_of_ge ((pow_le_pow_left₀ k le 8).trans
    (pow_le_pow_right₀ h (by decide : 8 ≤ 9)))) t

theorem unionRule (m : ℕ) (h : m ≤ 2) :
    m - m.choose 2 = if m = 0 then 0 else 1 := by
  interval_cases m <;> decide

theorem remainder (S G diag A B : ℝ) (k : S^2 = G + diag + A - B) (b : 0 ≤ B) :
    S^2 ≤ |G| + |diag| + A := by linarith [le_abs_self G, le_abs_self diag]

theorem collision {ι : Type} (s : Finset ι) (a : ι → ι → ℝ)
    (r : ι → ℝ) (row : ∀ x, ∑ y ∈ s, a x y = r x)
    (col : ∀ y, ∑ x ∈ s, a x y = r y) (G : ℝ) (tot : ∑ x ∈ s, r x = G) :
    (∑ x ∈ s, ∑ y ∈ s, a x y * (G - 2*r x - 2*r y + 2*a x y)) =
    G^2 - 4*(∑ x ∈ s, (r x)^2) + 2*(∑ x ∈ s, ∑ y ∈ s, (a x y)^2) := by
  have u : (∑ x ∈ s, ∑ y ∈ s, a x y * r y) = ∑ y ∈ s, (r y)^2 := by
    rw [sum_comm]
    simp_rw [← sum_mul, col, sq]
  have v : ∀ x y, a x y * (G - 2*r x - 2*r y + 2*a x y) =
      a x y*G - 2*(a x y*r x) - 2*(a x y*r y) + 2*(a x y)^2 := by
    intros; ring
  simp_rw [v, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [u]
  simp_rw [← sum_mul, row, tot, sq]
  ring

theorem rowBound (B H d : ℝ) (hd : 0 < d) (h : 0 ≤ H) :
    Real.sqrt (2*H/d) * (B*Real.sqrt (H/d)) = Real.sqrt 2 * B * H/d := by
  rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = Real.sqrt 2 * B * (Real.sqrt (H/d))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring

theorem margin : Real.log (8/3) < 99/100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 8/3)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 99/100) 5)
  norm_num [sum_range_succ, Nat.factorial]

open Filter Topology
theorem exclude (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    ¬ (∀ᶠ i in atTop, 1 ≤ Real.log (8/3) + e i) := by
  intro h
  have k := ge_of_tendsto (he.const_add (Real.log (8/3))) h
  linarith [margin]

end PairCut

#print axioms PairCut.triple
#print axioms PairCut.unionRule
#print axioms PairCut.remainder
#print axioms PairCut.collision
#print axioms PairCut.rowBound
#print axioms PairCut.margin
#print axioms PairCut.exclude
