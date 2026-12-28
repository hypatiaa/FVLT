import Actual
open Finset
namespace Shell
noncomputable def joint (r : ℝ) (n : ℕ) (w : ℕ → ℝ) (a : ℕ) :=
  (sector r 1 a n w + sector r 5 a n w)^2

noncomputable def energy (N : ℕ) :=
  let j := joint (Real.sqrt 3) (N+1) (weight N)
  (j 1+j 5+j 7+j 11)/4

theorem remaining (N : ℕ) : energy N = (M 1 (N+1) (weight N))^2 /36 := by
  simp only [energy,joint,s1_1,s1_5,s5_1,s5_5,s7_1,s7_5,s11_1,s11_5,amp]
  ring

theorem exact_examples : energy 6 = 0 ∧ energy 7 = 1/9 := by
  constructor <;> rw [remaining] <;>
    norm_num [M,mom,weight,sum_range_succ,mu_four,mu_six,
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2),
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3),
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5),
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7)]

-- Pairing signed dyadic residue sums. H = sum against the real mod-12
-- character positive on 1,11 and negative on 5,7.
theorem contrast (A B : ℝ) :
    (A+B)^2 - (A^2+B^2) = ((A+B)^2 - (B-A)^2)/2 := by ring
end Shell
#print axioms Shell.remaining
#print axioms Shell.exact_examples
