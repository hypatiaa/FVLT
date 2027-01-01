import SingletonGap
open Finset
namespace HitGrid
variable {ι : Type*}

theorem geometric (q : ℝ) (hq : 0 ≤ q) (u : ℕ) :
    (1-q)*(∑ k ∈ range u, q^k) ≤ 1 := by
  have e := geom_sum_mul q u
  nlinarith [show 0 ≤ q^u by positivity]

theorem witness (s : Finset ι) (v w : ι → ℝ) (h : ℝ)
    (ht : ∑ i ∈ s, w i < h) (hv : h ≤ |∑ i ∈ s, v i|) :
    ∃ i ∈ s, w i < |v i| := by
  by_contra! he
  exact (not_lt_of_ge ((hv.trans (abs_sum_le_sum_abs _ _)).trans (sum_le_sum he))) ht

theorem fourth (s : Finset ι) (v : ι → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (((s.filter (fun i => t < |v i|)).card:ℝ)*t^4) ≤ ∑ i ∈ s, (v i)^4 := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
  intro i hi
  simpa [← abs_pow,abs_of_nonneg (show 0 ≤ (v i)^4 by positivity)] using pow_le_pow_left₀ ht (mem_filter.mp hi).2.le 4

theorem shift (m : ℕ) (hm : 0 < m) (hits : ℝ) (cost : ℕ → ℝ) (C : ℝ)
    (ha : ∀ a ∈ range m, hits ≤ cost a)
    (hb : ∑ a ∈ range m, cost a ≤ (m:ℝ)*C) : hits ≤ C := by
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ) by positivity)).mp
  simpa using (sum_le_sum ha).trans hb

theorem scale (A t h C : ℝ) (k : ℕ) (hh : 0 < h)
    (ht : t = h/20*(9/10:ℝ)^k)
    (hm : A*t^4 ≤ C*h^2*(1/2:ℝ)^k) :
    A*h^2 ≤ 160000*C*(5000/6561:ℝ)^k := by
  subst t
  rw [mul_pow, pow_right_comm] at hm
  apply (mul_le_mul_iff_left₀ (show 0 < h^2*(9/10:ℝ)^(4*k) by positivity)).mp
  rw [pow_mul]
  have e : (5000/6561:ℝ)^k * ((9/10:ℝ)^4)^k = (1/2:ℝ)^k := by
    rw [← mul_pow]; norm_num
  rw [← e] at hm
  linarith

theorem total (A : ℕ → ℝ) (u : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (ha : ∀ k ∈ range u, A k ≤ 160000*C*(5000/6561:ℝ)^k) :
    ∑ k ∈ range u, A k ≤ 673000*C := by
  apply (sum_le_sum ha).trans
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (geometric (5000/6561) (by norm_num) u) hc]

theorem distinct (S D Q : ℝ)
    (he : S^4 = Q + (6*D-8)*S^2 - 3*D^2 + 6*D) :
    S^4 ≤ 2*Q + 30*D^2 + 12*D := by
  linarith [sq_nonneg (S^2-6*D),sq_nonneg S]

theorem reverse (S D Q : ℝ) (hd : 0 ≤ D)
    (he : S^4 = Q + (6*D-8)*S^2 - 3*D^2 + 6*D) :
    Q ≤ 2*S^4 + 3*D^2 + 16 := by
  nlinarith [sq_nonneg (S^2-4),mul_nonneg hd (sq_nonneg S)]

theorem recurrence (S D Q x : ℝ) (hx : x^3 = x)
    (he : Q = S^4 - (6*D-8)*S^2 + 3*D^2 - 6*D) :
    (S+x)^4 - (6*(D+x^2)-8)*(S+x)^2 + 3*(D+x^2)^2 - 6*(D+x^2) =
      Q + 4*x*(S^3-(3*D-2)*S) := by
  rw [he]
  linear_combination (-8*S-2*x)*hx

theorem threshold (u : ℕ) (h : ℝ) (hh : 0 < h) :
    2*(∑ k ∈ range u, h/20*(9/10:ℝ)^k) < h := by
  rw [← mul_sum]
  have e := geom_sum_mul (9/10:ℝ) u
  have z : (0:ℝ) < (9/10:ℝ)^u := by positivity
  linarith [mul_pos hh z,congrArg (fun x : ℝ => h*x) e]

theorem injectiveCharge {κ : Type*} (runs : Finset ι) (blocks : Finset κ)
    (pick : ι → κ) (h : Set.MapsTo pick runs blocks)
    (hi : Set.InjOn pick runs) : runs.card ≤ blocks.card :=
  card_le_card_of_injOn pick h hi

#print axioms threshold
#print axioms injectiveCharge
#print axioms distinct
#print axioms reverse
#print axioms recurrence
#print axioms geometric
#print axioms witness
#print axioms fourth
#print axioms shift
#print axioms scale
#print axioms total
end HitGrid
