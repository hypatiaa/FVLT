import Partners
open WindCap Finset
namespace Hit61
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
theorem meets :
    34889 ∈ Icc 1 (ht 596655622) ∧
    34891 ∈ members 596655622 34889 2 ∧ 41615 ∈ members 596655622 34889 2 := by
  simp only [members,S,slow,supp,mem_filter,mem_Icc]
  decide +kernel
theorem turn :
    41 * (Nat.factorial 40 % 34891) = 37 * 34891 ∧
    41 * (Nat.factorial 40 % 41615) = 37 * 41615 ∧
    Nat.gcd 34891 41615 = 41 := by decide +kernel
theorem opposite :
    inner ℝ (vec 596655622 34889 34891) (vec 596655622 34889 41615) = -1 := by
  rw [sameClockSign _ _ _ _ _ meets.2.1 meets.2.2]
  have h : (34891:ℕ).primeFactors.card + (41615:ℕ).primeFactors.card = 7 := by decide +kernel
  norm_num [h]
#print axioms meets
#print axioms turn
#print axioms opposite
end Hit61
