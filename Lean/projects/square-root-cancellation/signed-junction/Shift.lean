import Mathlib.NumberTheory.ArithmeticFunction.Moebius
open ArithmeticFunction Finset
namespace Shift2587
abbrev Z : ArithmeticFunction ℤ := ↑ArithmeticFunction.zeta
def cut (h : ℕ) : ArithmeticFunction ℤ := ⟨fun n => if n ≤ h then moebius n else 0, by simp⟩
theorem short_eval (h n : ℕ) (hn : n ≤ h) : (moebius - cut h) n = 0 := by
  change moebius n - (if n ≤ h then moebius n else 0) = 0
  rw [ite_eq_left hn, sub_self]
theorem tail_sq (h n : ℕ) (hn : n < (h+1)*(h+1)) :
    ((moebius - cut h) * (moebius - cut h)) n = 0 := by
  rw [mul_apply]
  apply sum_eq_zero
  intro p hp
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases ha : p.1 ≤ h
  · rw [short_eval _ _ ha, zero_mul]
  · have hb : p.2 ≤ h := by
      by_contra hd
      have ht : (h+1)*(h+1) ≤ p.1*p.2 := Nat.mul_le_mul (Nat.lt_of_not_ge ha) (Nat.lt_of_not_ge hd)
      exact (Nat.not_le_of_lt hn) (he ▸ ht)
    rw [short_eval _ _ hb, mul_zero]
theorem tail_vanish (h n : ℕ) (hn : n < (h+1)*(h+1)) :
    ((moebius - cut h) * (moebius - cut h) * Z) n = 0 := by
  rw [mul_apply]
  apply sum_eq_zero
  intro p hp
  obtain ⟨he, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hd : p.1 ∣ n := ⟨p.2, he.symm⟩
  rw [tail_sq _ _ (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd) hn), zero_mul]
theorem iden (D : ArithmeticFunction ℤ) :
    (moebius - D) * (moebius - D) * Z + D + D = moebius + D * D * Z := by
  have a : moebius * Z = 1 := moebius_mul_coe_zeta
  rw [sub_mul, mul_sub, mul_sub, sub_mul, sub_mul, sub_mul,
    mul_assoc moebius moebius Z, mul_assoc D moebius Z, mul_comm moebius D,
    mul_assoc D moebius Z, a, mul_one, mul_one,
    sub_sub_eq_add_sub, sub_add_cancel, add_right_comm, sub_add_cancel]
theorem point (h n : ℕ) (hl : h < n) (hh : n < (h+1)*(h+1)) :
    moebius n = - (cut h * cut h * Z) n := by
  have he := congrArg (fun F : ArithmeticFunction ℤ => F n) (iden (cut h))
  have hc : cut h n = 0 := by
    change (if n ≤ h then moebius n else 0) = 0
    rw [ite_eq_right (Nat.not_le_of_lt hl)]
  simp only [add_apply, tail_vanish h n hh, hc, add_zero] at he
  omega

def window (b x : ℕ) := (Ioc (x/2) x).filter fun q => q.Coprime b
theorem band_reduce (b x h : ℕ) (hl : h ≤ x/2) (hh : x < (h+1)*(h+1)) :
    (∑ q ∈ window b x, moebius q) = -∑ q ∈ window b x, (cut h * cut h * Z) q := by
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro q hq
  obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  exact point h q (lt_of_le_of_lt hl l) (lt_of_le_of_lt r hh)
#print axioms band_reduce
end Shift2587
