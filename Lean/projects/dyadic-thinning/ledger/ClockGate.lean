import CommonPair
namespace CommonPair
theorem gate (a b n r K : ℕ) (hn : 12 ≤ n) (hr : 0 < r)
    (lo : K < (n+1)*(a*r)) (hi : n*(b*r) ≤ K) : 12*b < 13*a := by
  have t : n*b < (n+1)*a := by
    exact Nat.lt_of_mul_lt_mul_right (show n*b*r < (n+1)*a*r by simpa only [mul_assoc] using lt_of_le_of_lt hi lo)
  by_cases e : b ≤ a
  · have : 0 < a := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at t
    omega
  have m := Nat.mul_le_mul_right (b-a) hn
  rw [Nat.mul_sub, Nat.mul_sub] at m
  rw [Nat.add_mul, one_mul] at t
  omega
theorem onlyPair (a b : ℕ) (ev : a = 1 ∨ a = 35 ∨ 55 ≤ a)
    (od : b ∈ [5,7,11,13,17,19,23,29,31,37,41])
    (x : 12*b < 13*a) (y : 12*a < 13*b) : a = 35 ∧ b = 37 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at od
  omega
theorem lastClock (n : ℕ) (h : n*37 < (n+1)*35) : n ≤ 17 := by omega
#print axioms gate
#print axioms onlyPair
#print axioms lastClock
end CommonPair
