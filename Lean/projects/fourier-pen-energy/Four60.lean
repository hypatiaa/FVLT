import Prime60
open WindCap Finset Prime60
namespace Four60
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
theorem four : members 1409 31 4 = {55,59,61,65} := by
  ext e
  constructor
  · intro h
    have original := h
    obtain ⟨hs,c⟩ := mem_filter.mp h
    have he := (mem_filter.mp (mem_filter.mp hs).1).1
    have ep := (mem_Icc.mp he).1
    have a : 4*(31*e) ≤ 6*1409 := (Nat.le_div_iff_mul_le (by omega : 0 < 31*e)).mp c.ge
    have b : 6*1409 < 5*(31*e) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 31*e)).mp
      (show clock 1409 31 e < 5 by omega)
    have l : 55 ≤ e := by omega
    have u : e ≤ 68 := by omega
    interval_cases e <;> first | decide | (exfalso; revert original; simp only [members,S,slow,supp,mem_filter,mem_Icc]; decide +kernel)
  · intro h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp only [members,S,slow,supp,mem_filter,mem_Icc] <;> decide +kernel
theorem totals : shared 1409 31 4 = 2 ∧ other 1409 31 4 = -6 := by
  have u : (31:ℕ).primeFactors.card = 1 := by decide +kernel
  have a : (55:ℕ).primeFactors.card = 2 := by decide +kernel
  have b : (59:ℕ).primeFactors.card = 1 := by decide +kernel
  have c : (61:ℕ).primeFactors.card = 1 := by decide +kernel
  have d : (65:ℕ).primeFactors.card = 2 := by decide +kernel
  norm_num [shared, other, partNet, four, sum_insert, vec,clock,
    EuclideanSpace.inner_single_left,u,a,b,c,d]
theorem bill : Capacity60.loss 1409 31 4 = 8 := by
  norm_num [Capacity60.loss, ← pairSplit, totals.1, totals.2]
def parity (a : ℕ) := a.primeFactors.card % 2
theorem negative_prime : ∀ a ∈ members 1409 31 4, parity a = 1 → a.Prime := by
  rw [four]
  decide +kernel
theorem zero_only {p b w : ℕ} (hp : p ∈ members 1409 31 4) (hb : b ∈ members 1409 31 4)
    (hm : parity p = 1) (hu : parity b = 0) (he : Same w p b) : w % p = 0 := by
  by_contra h
  have eq := prime_isolated (by decide) (negative_prime p hp hm) hp hb h he
  rw [eq, hm] at hu
  contradiction
theorem no_disjoint :
    ∀ a ∈ members 1409 31 4, ∀ b ∈ members 1409 31 4,
    ∀ c ∈ members 1409 31 4, ∀ d ∈ members 1409 31 4,
    [a,b,c,d].Nodup → 1 < Nat.gcd a b → Nat.gcd c d = 1 →
    (parity a + parity b) % 2 = (parity c + parity d) % 2 := by
  rw [four]
  decide +kernel
#print axioms bill
#print axioms zero_only
#print axioms no_disjoint
end
end Four60
