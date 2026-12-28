import Partners
open Finset WindCap
namespace Capacity60
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
theorem seven : members 3009 47 4 = {77,79,83,85,89,91,95} := by
  ext e
  constructor
  · intro h
    have original := h
    obtain ⟨hs,c⟩ := mem_filter.mp h
    have he := (mem_filter.mp (mem_filter.mp hs).1).1
    have ep := (mem_Icc.mp he).1
    have a : 4*(47*e) ≤ 6*3009 := (Nat.le_div_iff_mul_le (by omega : 0 < 47*e)).mp c.ge
    have b : 6*3009 < 5*(47*e) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 47*e)).mp
      (show clock 3009 47 e < 5 by omega)
    have l : 76 ≤ e := by omega
    have u : e ≤ 96 := by omega
    interval_cases e <;> first | decide | (exfalso; revert original; simp only [members,S,slow,supp,mem_filter,mem_Icc]; decide +kernel)
  · intro h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [members,S,slow,supp,mem_filter,mem_Icc] <;> decide +kernel

set_option maxRecDepth 6000 in
theorem totals : shared 3009 47 4 = 4 ∧ other 3009 47 4 = -10 := by
  have h77 : (77:ℕ).primeFactors.card = 2 := by decide +kernel
  have h79 : (79:ℕ).primeFactors.card = 1 := by decide +kernel
  have u : (47:ℕ).primeFactors.card = 1 := by decide +kernel
  have a : (83:ℕ).primeFactors.card = 1 := by decide +kernel
  have b : (85:ℕ).primeFactors.card = 2 := by decide +kernel
  have c : (89:ℕ).primeFactors.card = 1 := by decide +kernel
  have d : (91:ℕ).primeFactors.card = 2 := by decide +kernel
  have e : (95:ℕ).primeFactors.card = 2 := by decide +kernel
  norm_num [shared, other, partNet, seven, sum_insert, vec,clock,
    EuclideanSpace.inner_single_left,u,a,b,c,d,e,h77,h79]
#print axioms totals
def loss (x d n : ℕ) : ℝ := n * (max (shared x d n) 0 + max (other x d n) 0 - max (cross x d n) 0)
theorem bill : loss 3009 47 4 = 16 := by
  norm_num [loss, ← pairSplit, totals.1, totals.2]
theorem shortfall {k : ℕ}
    (useOnce : Fin k × Fin 4 ↪ ↥(members 3009 47 4)) :
    (2:ℝ) * 4 * k + 8 ≤ loss 3009 47 4 := by
  have h := Fintype.card_le_of_injective _ useOnce.injective
  simp [seven] at h
  rw [bill]
  have hk : k ≤ 1 := by omega
  have hkr : (k:ℝ) ≤ 1 := by exact_mod_cast hk
  linarith
#print axioms seven
#print axioms bill
#print axioms shortfall
end
end Capacity60
