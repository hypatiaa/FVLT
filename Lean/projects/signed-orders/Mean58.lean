import Order58
open Finset ArithmeticFunction Wheel57
namespace Mean58
noncomputable section
def avgSum (W x : ℕ) (f : ℕ → ℤ) :=
  ∑ k ∈ range (x+1) with k.Coprime W, f (x/k)

lemma local_sum (W n : ℕ) :
    (∑ k ∈ n.divisors with k.Coprime W, w W (n/k)) = if n=1 then 1 else 0 := by
  by_cases c : n.Coprime W
  · rw [sum_filter]
    calc
      _ = ∑ k ∈ n.divisors, moebius (n/k) := by
        apply sum_congr rfl
        intro k hk
        have d := (Nat.mem_divisors.mp hk).1
        rw [ite_eq_left (c.of_dvd_left d), w, ite_eq_left (c.of_dvd_left (Nat.div_dvd_of_dvd d))]
      _ = _ := by rw [Nat.sum_div_divisors, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  · have ne : n ≠ 1 := by intro h; subst n; simp at c
    rw [ite_eq_right ne]
    apply sum_eq_zero
    intro k hk
    obtain ⟨hk,ck⟩ := mem_filter.mp hk
    have h : ¬(n/k).Coprime W := by
      intro h
      apply c
      have a := ck.mul_left h
      rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hk).1] at a
    simp [w,h]

theorem rough_total (W x : ℕ) : avgSum W x (M W) = if x=0 then 0 else 1 := by
  unfold avgSum
  induction x with
  | zero => simp [M]
  | succ x ih =>
    have e : (∑ k ∈ range (x+2) with k.Coprime W, M W (x/k)) = if x = 0 then 0 else 1 := by
      rw [sum_filter,sum_range_succ,← sum_filter,ih,Nat.div_eq_of_lt (Nat.lt_succ_self x)]
      simp [M]
    have h : (∑ k ∈ range (x+2) with k.Coprime W, M W ((x+1)/k)) -
        (∑ k ∈ range (x+2) with k.Coprime W, M W (x/k)) = if x+1=1 then 1 else 0 := by
      rw [← sum_sub_distrib]
      simp_rw [stepDiv]
      rw [← sum_filter,filter_filter,← local_sum W (x+1),
          ← Nat.filter_dvd_eq_divisors (Nat.succ_ne_zero x),filter_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [mem_filter]
      tauto
    rw [e] at h
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hx : x = 0
    · rw [ite_eq_left hx, ite_eq_left (show x+1 = 1 by omega), sub_zero] at h
      exact h
    · rw [ite_eq_right hx, ite_eq_right (show x+1 ≠ 1 by omega), sub_eq_zero] at h
      exact h

lemma shifted (W x d : ℕ) (hd : 0 < d) (hle : d ≤ x) :
    avgSum W x (fun t => M W (t/d)) = 1 := by
  have hp : 0 < x/d := Nat.div_pos hle hd
  have h := rough_total W (x/d)
  rw [ite_eq_right hp.ne'] at h
  rw [← h]
  unfold avgSum
  simp_rw [Nat.div_div_eq_div_mul, Nat.mul_comm _ d]
  symm
  apply sum_subset (filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.div_le_self _ _))))
  intro k hk h
  have he := (mem_filter.mp hk).2
  have l : x/d < k := by
    by_contra! hn
    exact h (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩)
  rw [Nat.mul_comm, Nat.div_eq_of_lt ((Nat.div_lt_iff_lt_mul hd).mp l)]
  simp [M]

def echoes (W B x : ℕ) :=
  ∑ d ∈ B.divisors.erase 1, moebius d * M W (x/d)

theorem opposite (W B x : ℕ) (hb : 1 < B) (hx : B ≤ x) :
    avgSum W x (M W) = 1 ∧ avgSum W x (echoes W B) = -1 := by
  constructor
  · rw [rough_total,ite_eq_right (by omega)]
  unfold avgSum echoes
  rw [sum_comm]
  have h : (∑ d ∈ B.divisors, moebius d) = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply, ite_eq_right (by omega)]
  rw [← add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨one_dvd B, by omega⟩), moebius_apply_one] at h
  trans ∑ d ∈ B.divisors.erase 1, moebius d
  · apply sum_congr rfl
    intro d hd
    have hd' := (mem_erase.mp hd).2
    have he := shifted W x d (Nat.pos_of_mem_divisors hd') ((Nat.le_of_dvd (by omega : 0 < B)
      (Nat.mem_divisors.mp hd').1).trans hx)
    unfold avgSum at he
    rw [← mul_sum,he,mul_one]
  · omega

#print axioms opposite
end
end Mean58
