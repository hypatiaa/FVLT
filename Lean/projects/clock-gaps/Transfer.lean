import Mathlib
open Finset
namespace Transfer
variable {p : ℕ} [NeZero p]
def sign (a : ZMod p) : ℚ := if a = 0 then -1 else 1
def pair (t a : ZMod p) := sign a * sign (a+t)

omit [NeZero p] in
theorem splitPair (t : ZMod p) (ht : t ≠ 0) (a : ZMod p) :
    pair t a = 1 - (if a = 0 then 2 else 0) - (if a+t = 0 then 2 else 0) := by
  unfold pair sign
  by_cases h : a = 0
  · subst a; simp [ht]; norm_num
  · split_ifs <;> simp_all; norm_num

theorem act (t : ZMod p) (ht : t ≠ 0) (c : ZMod p → ℚ) (x : ZMod p) :
    ∑ i, c i * pair t (x-i) = (∑ i, c i) - 2 * c x - 2 * c (x+t) := by
  simp_rw [splitPair t ht, mul_sub, mul_one, mul_ite, mul_zero, sub_eq_zero,
    show ∀ i : ZMod p, x - i + t = x + t - i from fun i => by abel]
  simp [sum_sub_distrib, sub_eq_zero, mul_comm]

theorem constantMode (t : ZMod p) (ht : t ≠ 0) (x : ZMod p) :
    ∑ i : ZMod p, pair t (x-i) = (p:ℚ) - 4 := by
  have h := act t ht (fun _ => 1) x
  simp [ZMod.card] at h
  linarith

theorem independent (t : ZMod p) (ht : t ≠ 0) (odd : Odd p) (large : 5 ≤ p) :
    LinearIndependent ℚ (fun i : ZMod p => fun x : ZMod p => pair t (x-i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eq (x : ZMod p) : (∑ i, c i) - 2 * c x - 2 * c (x+t) = 0 := by
    rw [← act t ht]
    simpa [Finset.sum_apply] using congrFun hc x
  have alt (n : ℕ) (x : ZMod p) :
      4 * c (x + n • t) - (∑ i, c i) = (-1:ℚ)^n * (4 * c x - (∑ i, c i)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, pow_succ]
      linarith [eq (x + n • t)]
  have four (x : ZMod p) : 4 * c x = ∑ i, c i := by
    have h := alt p x
    rw [odd.neg_one_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero] at h
    linarith
  have tot := sum_congr (s₁ := univ) rfl (fun i _ => four i)
  rw [← mul_sum, sum_const, nsmul_eq_mul, card_univ, ZMod.card] at tot
  have nz : (p:ℚ) ≠ 4 := by exact_mod_cast (by omega : p ≠ 4)
  have z : (∑ i, c i) = 0 := (mul_eq_zero.mp
    (show ((p:ℚ)-4)*(∑ i, c i) = 0 by linarith)).resolve_left (sub_ne_zero.mpr nz)
  intro i
  linarith [four i]
#print axioms independent
theorem nonzeroResidues (t : ZMod p) (ht : t ≠ 0) :
    ∑ a ∈ (univ : Finset (ZMod p)).erase 0, pair t a = (p:ℚ) - 3 := by
  have h := act t ht (fun _ => 1) 0
  simp only [zero_sub, one_mul, sum_const, nsmul_eq_mul, card_univ, ZMod.card] at h
  have hneg : ∑ i : ZMod p, pair t (-i) = ∑ i : ZMod p, pair t i :=
    Equiv.sum_comp (Equiv.neg _) (pair t)
  have h0 : pair t 0 = -1 := by simp [pair, sign, ht]
  have hs := add_sum_erase (univ : Finset (ZMod p)) (pair t) (mem_univ 0)
  linarith

theorem centeredKernel (t : ZMod p) (ht : t ≠ 0) (odd : Odd p)
    (m : ℚ) (c : ZMod p → ℚ)
    (zero : ∀ x, ∑ i, c i * (pair t (x-i) - m) = 0) :
    ∀ x y, c x = c y := by
  let C := (∑ i, c i) - (∑ i, c i * m)
  have eq (x : ZMod p) : 2 * c x + 2 * c (x+t) = C := by
    have h := zero x
    simp_rw [mul_sub, sum_sub_distrib, act t ht] at h
    unfold C
    linarith
  have alt (n : ℕ) (x : ZMod p) :
      4 * c (x + n • t) - C = (-1:ℚ)^n * (4 * c x - C) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, pow_succ]
      linarith [eq (x + n • t)]
  have four (x : ZMod p) : 4 * c x = C := by
    have h := alt p x
    rw [odd.neg_one_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero] at h
    linarith
  intro x y
  linarith [four x, four y]

theorem blockRank (f : ℤ → ℚ) (h : ℕ) (x : ℤ)
    (live : f x ≠ 0)
    (emptyBefore : ∀ d : ℕ, 0 < d → d ≤ h → f (x-d) = 0) :
    LinearIndependent ℚ (fun i : Fin (h+1) => fun y : ℤ => f (y-i.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! bad
  let s := univ.filter (fun i => c i ≠ 0)
  have ne : s.Nonempty := by simpa [s, Finset.Nonempty] using bad
  let j := s.min' ne
  have hj : c j ≠ 0 := (mem_filter.mp (s.min'_mem ne)).2
  have z : ∑ i : Fin (h+1), c i * f (x+j.val-i.val) = 0 := by
    simpa [Finset.sum_apply] using congrFun hc (x+j.val)
  rw [sum_eq_single j] at z
  · rw [add_sub_cancel_right] at z
    exact (mul_ne_zero hj live) z
  · intro i _ hij
    by_cases hi : c i = 0
    · simp [hi]
    have le : j ≤ i := s.min'_le _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have lt : j.val < i.val := Fin.lt_def.mp (lt_of_le_of_ne le (Ne.symm hij))
    rw [show x + (j.val:ℤ) - i.val = x - ((i.val-j.val:ℕ):ℤ) by omega,
      emptyBefore _ (by omega) (by omega), mul_zero]
  · simp
#print axioms nonzeroResidues
#print axioms centeredKernel
#print axioms blockRank
end Transfer
