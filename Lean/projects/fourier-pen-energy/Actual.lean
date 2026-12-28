import Weighted
open ArithmeticFunction Finset
namespace Shell

noncomputable def weight (N k : ℕ) : ℝ :=
  ∑ i ∈ range (N/k + 1), (moebius i : ℝ)

noncomputable def change (N : ℕ) :=
  let c := cross (Real.sqrt 3) (N+1) (weight N)
  (c 1 + c 5 + c 7 + c 11)/4

lemma mu_six : moebius 6 = 1 := by
  rw [show 6 = (2:ℕ)*3 by decide,isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 2 3),
    moebius_apply_prime (by decide : Nat.Prime 2),moebius_apply_prime (by decide : Nat.Prime 3)]
  norm_num

lemma mu_four : moebius 4 = 0 := by
  simpa using moebius_apply_prime_pow (by decide : Nat.Prime 2) (by decide : (2:ℕ) ≠ 0)

set_option maxHeartbeats 1200000
theorem both_signs : change 6 = -1/24 ∧ change 7 = 1/72 := by
  have h := mean_cross (Real.sqrt 3) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  constructor <;> unfold change <;> dsimp only <;> rw [h] <;>
    norm_num [M,mom,weight,sum_range_succ,mu_four,mu_six,
      moebius_apply_prime (by decide : Nat.Prime 2),moebius_apply_prime (by decide : Nat.Prime 3),
      moebius_apply_prime (by decide : Nat.Prime 5),moebius_apply_prime (by decide : Nat.Prime 7)]

end Shell
#print axioms Shell.both_signs
