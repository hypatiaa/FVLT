import Prime60
open WindCap Finset
namespace Hit60
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
theorem meets :
    10009 ∈ Icc 1 (ht 47481409) ∧
    10013 ∈ members 47481409 10009 2 ∧ 11935 ∈ members 47481409 10009 2 := by
  simp only [members,S,slow,supp,mem_filter,mem_Icc]
  decide +kernel
theorem turn :
    31 * (Nat.factorial 30 % 10013) = 19 * 10013 ∧
    31 * (Nat.factorial 30 % 11935) = 19 * 11935 ∧
    Nat.gcd 10013 11935 = 31 := by decide +kernel
theorem opposite :
    inner ℝ (vec 47481409 10009 10013) (vec 47481409 10009 11935) = -1 := by
  rw [sameClockSign _ _ _ _ _ meets.2.1 meets.2.2]
  have h : (10013:ℕ).primeFactors.card + (11935:ℕ).primeFactors.card = 7 := by decide +kernel
  norm_num [h]
#print axioms meets
#print axioms turn
#print axioms opposite
end Hit60
