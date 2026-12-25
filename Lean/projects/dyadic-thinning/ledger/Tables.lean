import Bridge
namespace WindCap.Gram

-- Interior reversal entering block 13. Numerical inputs from the external sweeps.
theorem row91625619457 : ( 30750918226 : ℕ ) * 268435456 ≤ 17962226367059901075 ∧ 17962226367059901075 ≤ 91625619457 * 268435456 ∧ 4 * 18087125460 ≤ 91625619457 ∧ 9 * 7531120032 ≤ 91625619457 ∧ 4 * 277955812 < 5 * 243198893 := by decide
#print axioms row91625619457
-- Interior reversal entering block 13. Numerical inputs from the external sweeps.
theorem row91625968982 : ( 30699711863 : ℕ ) * 4294967296 ≤ 358227377342962126075 ∧ 358227377342962126075 ≤ 91625968982 * 4294967296 ∧ 4 * 18050755016 ≤ 91625968982 ∧ 9 * 7968471025 ≤ 91625968982 ∧ 4 * 280264890 < 5 * 241242382 := by decide
#print axioms row91625968982
-- Interior reversal entering block 5. Numerical inputs from the external sweeps.
theorem row366503875926 : ( 109284315343 : ℕ ) * 17179869184 ≤ 4929699655732545266475 ∧ 4929699655732545266475 ≤ 366503875926 * 17179869184 ∧ 4 * 66897805603 ≤ 366503875926 ∧ 9 * 24786045252 ≤ 366503875926 ∧ 4 * 1351936 < 5 * 1211743 := by decide
#print axioms row366503875926
-- Interior reversal entering block 11. Numerical inputs from the external sweeps.
theorem row1466015503702 : ( 450263919738 : ℕ ) * 274877906944 ≤ 316970435441723421573125 ∧ 316970435441723421573125 ≤ 1466015503702 * 274877906944 ∧ 4 * 309733611116 ≤ 1466015503702 ∧ 9 * 75350482818 ≤ 1466015503702 ∧ 4 * 512591770 < 5 * 430635487 := by decide
#print axioms row1466015503702
-- Interior reversal entering block 3. Numerical inputs from the external sweeps.
theorem row5864062014806 : ( 1975645834160 : ℕ ) * 1099511627776 ≤ 5607895730570843689443025 ∧ 5607895730570843689443025 ≤ 5864062014806 * 1099511627776 ∧ 4 * 1447763192161 ≤ 5864062014806 ∧ 9 * 185927657427 ≤ 5864062014806 ∧ 4 * 1559670 < 5 * 1403861 := by decide
#print axioms row5864062014806
-- Interior reversal entering block 3. Numerical inputs from the external sweeps.
theorem row3386338385681 : ( 1217950330999 : ℕ ) * 274877906944 ≤ 739812896417388729683255 ∧ 739812896417388729683255 ≤ 3386338385681 * 274877906944 ∧ 4 * 821962209366 ≤ 3386338385681 ∧ 9 * 145745739305 ≤ 3386338385681 ∧ 4 * 873868 < 5 * 1085735 := by decide
#print axioms row3386338385681
open Finset WindCap.Family
variable {n : ℕ} (a b c : Blocks n)
theorem sharpCap (x : ℤ)
    (h : 4 * W a 0 0 ≤ x) (r : 9 * W 0 b c ≤ x) :
    36 * W a b c ≤ 25 * x := by
  have e : 6 * W a b c ≤ 10 * W a 0 0 + 15 * W 0 b c := by
    unfold W
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have le : (∑ j, |signed a b c i j|) ≤
        (∑ j, |signed a 0 0 i j|) + ∑ j, |signed 0 b c i j| := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro j _
      simpa [signed, add_assoc] using abs_add_le (a i j) (b i j + c i j)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2) (by decide : (0 : ℤ) ≤ 6)).trans
    nlinarith [sq_nonneg (2 * (∑ j, |signed a 0 0 i j|) - 3 * ∑ j, |signed 0 b c i j|)]
  omega
#print axioms sharpCap
end WindCap.Gram
