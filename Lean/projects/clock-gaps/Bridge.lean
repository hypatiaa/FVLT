import Mix
open ArithmeticFunction Finset
namespace Mix
theorem value_eq (d n : ℕ) (pos : 0 < n) (bound : n < 2^(d+1)) :
    value d n = moebius n := by
  induction d generalizing n with
  | zero =>
    have : n = 1 := by norm_num at bound; omega
    subst n
    simp [value]
  | succ d ih =>
    by_cases h : n = 1
    · simp [h,value]
    rw [value, ite_eq_right h]
    let p := n.minFac
    let m := n / p
    have hp : p.Prime := Nat.minFac_prime h
    have eq : p*m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hm : 0 < m := by
      by_contra! hn
      have : m = 0 := Nat.eq_zero_of_le_zero hn
      rw [this,mul_zero] at eq
      omega
    have hb : m < 2^(d+1) := by
      have le := Nat.mul_le_mul_right m hp.two_le
      rw [pow_succ] at bound
      omega
    change (if m%p = 0 then 0 else -value d m) = moebius n
    rw [← eq]
    split
    · rename_i hd
      symm
      apply moebius_eq_zero_of_not_squarefree
      intro sq
      exact (hp.coprime_iff_not_dvd.mp (Nat.squarefree_mul_iff.mp sq).1)
        (Nat.dvd_of_mod_eq_zero hd)
    · rename_i hd
      have cop := hp.coprime_iff_not_dvd.mpr (mt Nat.mod_eq_zero_of_dvd hd)
      rw [isMultiplicative_moebius.map_mul_of_coprime cop, moebius_apply_prime hp, ih m hm hb]
      ring

def actual (k : ℕ) : ℤ × ℤ × ℤ :=
  let a := 4097 + 8*k
  let b := a + 6
  if a%3 = 0 then (0,0,0) else
  let s := moebius a * moebius b
  if a.Prime then
    if b.Prime then (s,0,0) else (0,s,0)
  else if b.Prime then (0,s,0) else (0,0,s)

theorem exact : ∑ k ∈ range 512, actual k = (38,-69,38) := by
  have aux (n : ℕ) : ∑ k ∈ range n, entry k = tally n := by
    induction n with
    | zero => rw [sum_range_zero, tally]; rfl
    | succ n ih => rw [sum_range_succ, ih, tally]
  rw [← result, ← aux]
  refine sum_congr rfl ?_
  intro k hk
  rw [mem_range] at hk
  have ha : 2 ≤ 4097 + 8*k := by omega
  have hb : 2 ≤ 4097 + 8*k + 6 := by omega
  simp only [actual, entry, Nat.prime_def_minFac, ha, hb, true_and,
    value_eq 14 (4097+8*k) (by omega) (by norm_num; omega),
    value_eq 14 (4097+8*k+6) (by omega) (by norm_num; omega)]
#print axioms exact
end Mix
