import Excess49
open Finset
namespace Block49
variable {ι : Type} (s : Finset ι) (P H : ι → ℝ) (q : ℝ)
theorem count_gap (hP : ∀ i ∈ s, 0 ≤ P i) (err : ℝ) (he : 0 ≤ err)
    (variance : (∑ i ∈ s, (P i - q)^2) * (∑ i ∈ s, (H i - P i - q)^2) ≤ err^2) :
    q * (∑ i ∈ s, H i) - s.card * q^2 - err ≤
      ∑ i ∈ s, (P i * H i - P i * (P i - 1)) := by
  have cs := (sum_mul_sq_le_sq_mul_sq s (fun i => P i - q) (fun i => H i - P i - q)).trans variance
  have bound : -err ≤ ∑ i ∈ s, (P i - q)*(H i - P i - q) := by nlinarith
  have h : q * (∑ i ∈ s, H i) - s.card * q^2 +
      (∑ i ∈ s, (P i - q)*(H i - P i - q)) ≤
      ∑ i ∈ s, (P i * H i - P i * (P i - 1)) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i hi => by nlinarith [hP i hi]
  linarith
theorem strict : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<3)]
  linarith [Real.exp_one_lt_d9]
#print axioms count_gap
#print axioms strict
end Block49
