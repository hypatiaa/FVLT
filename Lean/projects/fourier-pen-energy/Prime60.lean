import Capacity60
open WindCap Finset
namespace Prime60
def Same (w a b : ℕ) : Prop := w % a * b = w % b * a
theorem lessTwice {x d n a b : ℕ} (hn : 0 < n)
    (ha : a ∈ members x d n) (hb : b ∈ members x d n) : b < 2*a := by
  have ca := (mem_filter.mp ha).2
  have cb := (mem_filter.mp hb).2
  unfold clock at ca cb
  have hd : 0 < d*a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.div_zero] at ca
    omega
  have lo := Nat.mul_le_of_le_div _ _ _ (show n ≤ 6*x/(d*b) from cb.ge)
  have hi := (Nat.div_lt_iff_lt_mul hd).mp (show 6*x/(d*a) < n+1 by omega)
  by_contra! h
  have m := Nat.mul_le_mul_left n (Nat.mul_le_mul_left d h)
  have l := Nat.mul_le_mul_right (d*a) (show n+1 ≤ n*2 by omega)
  nlinarith

theorem prime_isolated {x d n p b w : ℕ} (hn : 0 < n)
    (hp : p.Prime) (ha : p ∈ members x d n) (hb : b ∈ members x d n)
    (hne : w % p ≠ 0) (he : Same w p b) : b = p := by
  have h : p ∣ w % p * b := he.symm ▸ (dvd_mul_left p (w % b))
  have hd : p ∣ b := (hp.dvd_mul.mp h).resolve_left (fun u =>
    hne (Nat.eq_zero_of_dvd_of_lt u (Nat.mod_lt _ hp.pos)))
  have hl := lessTwice hn ha hb
  have hr := lessTwice hn hb ha
  obtain ⟨k,rfl⟩ := hd
  have hk : k < 2 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left p h]
  interval_cases k <;> simp_all

theorem clock_lower {x d n e : ℕ} (hd : d ∈ Icc 1 (ht x))
    (he : e ∈ members x d n) : 2 ≤ n := by
  obtain ⟨hs,c⟩ := mem_filter.mp he
  obtain ⟨el,eu⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hs).1).1
  obtain ⟨dl,du⟩ := mem_Icc.mp hd
  rw [← c,clock,Nat.le_div_iff_mul_le (Nat.mul_pos dl el)]
  have t : ht x * ht x ≤ 3*x := Nat.sqrt_le _
  nlinarith [Nat.mul_le_mul du eu]

theorem narrow {x d n a b : ℕ} (hd : d ∈ Icc 1 (ht x))
    (ha : a ∈ members x d n) (hb : b ∈ members x d n) : 2*b < 3*a := by
  have hn := clock_lower hd ha
  have ca := (mem_filter.mp ha).2
  have cb := (mem_filter.mp hb).2
  unfold clock at ca cb
  have hd' : 0 < d*a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.div_zero] at ca
    omega
  have lo := Nat.mul_le_of_le_div _ _ _ (show n ≤ 6*x/(d*b) from cb.ge)
  have hi := (Nat.div_lt_iff_lt_mul hd').mp (show 6*x/(d*a) < n+1 by omega)
  by_contra! h
  have m := Nat.mul_le_mul_left n (Nat.mul_le_mul_left d h)
  have l := Nat.mul_le_mul_right (d*a) (show 2*(n+1) ≤ n*3 by omega)
  nlinarith
theorem wilson_pair_excluded {x d n : ℕ} (hd : d ∈ Icc 1 (ht x))
    (ha : 9061 ∈ members x d n) (hb : 15785 ∈ members x d n) : False := by
  have := narrow hd ha hb
  omega
#print axioms prime_isolated
#print axioms wilson_pair_excluded
end Prime60
