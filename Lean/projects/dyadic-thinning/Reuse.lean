import Charge
open Finset
set_option maxHeartbeats 1200000
namespace WindCap
noncomputable section
-- Demand excludes the base layer itself.
def demand (x : ℕ) := ∑ j ∈ (range (depth x)).filter (fun i => 4 < i),
    4^(j-4) * stock x j (ht x)
def reuse (x k : ℕ) := demand x ≤ k * stock x 4 (ht x)
theorem reuseIff (x k : ℕ) : reuse x k ↔
    Nonempty (Fin (demand x) ↪ Fin k × Fin (stock x 4 (ht x))) := by
  simp [Function.Embedding.nonempty_iff_card_le, reuse]
theorem priceCap (x : ℕ) : price x ≤ 256 * (Q x 4 + (demand x:ℝ)) := by
  unfold price demand
  push_cast
  rw [← sum_filter_add_sum_filter_not (range (depth x)) (fun i => 4 < i)]
  have e : ∑ j ∈ (range (depth x)).filter (fun i => 4 < i), (4:ℝ)^j * Q x j =
      256 * ∑ j ∈ (range (depth x)).filter (fun i => 4 < i),
        (4:ℝ)^(j-4) * (stock x j (ht x):ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have a := (mem_filter.mp hj).2
    rw [stockQ, ← mul_assoc]
    congr 1
    calc
      _ = (4:ℝ)^(4+(j-4)) := by rw [Nat.add_sub_of_le a.le]
      _ = _ := by rw [pow_add]; norm_num
  rw [e, mul_add,add_comm]
  apply add_le_add_left
  calc
    _ ≤ ∑ j ∈ (range (depth x)).filter (fun i => ¬ 4 < i),
        (if j = 4 then 256 * Q x 4 else 0) := by
      apply sum_le_sum
      intro j hj
      have a := (mem_filter.mp hj).2
      split_ifs with b
      · subst j; norm_num
      · have z (d : ℕ) : layer x d j = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro n hn
          have := ((layers x d n j).mp hn).2.1
          omega
        simp [Q,z]
    _ ≤ 256 * Q x 4 := by
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · unfold Q; positivity
theorem reuseSuffices (k : ℕ) (h : ∀ x : ℕ, 0 < x → reuse x k) : U A := by
  have q (x : ℕ) : 0 ≤ Q x 4 := by unfold Q; positivity
  apply sufficient
  intro m hm
  obtain ⟨C,hc,hq⟩ := countControl 4 m hm
  refine ⟨(256*(1+(k:ℝ)))^m * C,by positivity,?_⟩
  intro x hx
  have d : (demand x:ℝ) ≤ (k:ℝ) * Q x 4 := by
    rw [← stockQ]; exact_mod_cast (show demand x ≤ _ from h x hx)
  have v : price x ≤ 256*(1+(k:ℝ))*Q x 4 := by
    apply (priceCap x).trans
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right d _) (by norm_num)
  have p : 0 ≤ price x := by exact sum_nonneg (fun j _ => mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _)))
  apply (pow_le_pow_left₀ p v m).trans
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq x hx) (by positivity)
theorem fourUses (x : ℕ) (b : stock x 4 (ht x) = 10468873970110)
    (h : demand x = 34186142751208) : ¬reuse x 3 ∧ reuse x 4 := by
  unfold reuse
  rw [b,h]
  norm_num
#print axioms fourUses
#print axioms reuseIff
#print axioms priceCap
#print axioms reuseSuffices
end
end WindCap
