import Charge
open Finset
namespace WindCap
noncomputable section
set_option maxHeartbeats 1300000
theorem packetWidth (x d j n : ℕ) (hd : 0 < d) (hn : n ∈ layer x d j) :
    2^j * d * n^2 ≤ 6*x := by
  let s := (S x d).filter (fun e => clock x d e = n)
  have t : ‖packet x d n‖ ≤ (s.card:ℝ) := by
    apply le_trans (norm_sum_le s _)
    simpa using sum_le_sum (s:=s) (fun e _ => unit x d e)
  have c : 2^j < s.card := by
    exact_mod_cast ((layers x d n j).mp hn).2.2.1.trans_le t
  have ne := card_pos.mp (lt_trans (by positivity) c)
  let a := s.min' ne
  let b := s.max' ne
  have mem (e) (he : e ∈ s) : 0 < e ∧ clock x d e = n := by
    obtain ⟨he,hclock⟩ := mem_filter.mp he
    exact ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp he).1).1).1,hclock⟩
  obtain ⟨ha,ca⟩ := mem a (s.min'_mem ne)
  obtain ⟨hb,cb⟩ := mem b (s.max'_mem ne)
  have sub : s ⊆ Icc a b := fun e he => mem_Icc.mpr ⟨s.min'_le e he,s.le_max' e he⟩
  have k := card_le_card sub
  rw [Nat.card_Icc] at k
  have ab : a ≤ b := s.min'_le _ (s.max'_mem ne)
  have le : 2^j + a ≤ b := by omega
  have z : 6*x < (n+1)*(d*a) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hd ha)).mp
    change clock x d a < n+1
    omega
  have v : n*(d*b) ≤ 6*x := cb ▸ (show clock x d b * (d*b) ≤ 6*x from Nat.div_mul_le_self _ _)
  have u : n*b < (n+1)*a := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    nlinarith only [v,z]
  have r : n*2^j ≤ b := by nlinarith only [u,Nat.mul_le_mul_left n le,le]
  apply le_trans _ v
  nlinarith only [Nat.mul_le_mul_left (n*d) r]
theorem rowDecay (x d j : ℕ) (hd : 0 < d) :
    2^j * d * (layer x d j).card^2 ≤ 6*x := by
  rcases (layer x d j).eq_empty_or_nonempty with z|h
  · simp [z]
  let m := (layer x d j).max' h
  have sub : layer x d j ⊆ Icc 1 m := fun n hn =>
    mem_Icc.mpr ⟨(dual x d n ((layers x d n j).mp hn).1).1,le_max' _ _ hn⟩
  have r : (layer x d j).card ≤ m := by simpa using card_le_card sub
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r 2))
    (packetWidth x d j m hd (max'_mem _ h))
theorem layerDecay (x j : ℕ) :
    (2:ℝ)^j * Q x j ≤ 6*(x:ℝ)*(1 + Real.log (ht x)) := by
  have a := harmonic_le_one_add_log (ht x)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at a
  apply le_trans _ (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 6*(x:ℝ)))
  unfold Q
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro d hd
  have hp : 0 < d := (mem_Icc.mp hd).1
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [mul_right_comm]
  exact_mod_cast rowDecay x d j hp
#print axioms packetWidth
#print axioms rowDecay
#print axioms layerDecay
end
end WindCap
