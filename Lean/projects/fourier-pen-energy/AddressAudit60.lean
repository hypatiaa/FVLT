import Partners
import Wilson59

open Finset ArithmeticFunction WindCap
open scoped Classical

namespace Audit60

noncomputable section

/-- All cross-class opposite-sign pairs in the 1409 packet meet the positive
shared pair in a physical endpoint.  This is the disjointness obstruction. -/
def otherOddPairs (x d n : ℕ) : Finset (ℕ × ℕ) :=
  ((members x d n ×ˢ members x d n).filter
    (fun p => p.1 ≠ p.2 ∧ ¬ 1 < Nat.gcd p.1 p.2 ∧
      (p.1.primeFactors.card + p.2.primeFactors.card) % 2 = 1))

theorem counter_members : members 1409 31 4 = {55,59,61,65} := by
  decide +kernel

theorem counter_parts : shared 1409 31 4 = 2 ∧ other 1409 31 4 = -6 := by
  have u : (31:ℕ).primeFactors.card = 1 := by decide +kernel
  have a : (55:ℕ).primeFactors.card = 2 := by decide +kernel
  have b : (59:ℕ).primeFactors.card = 1 := by decide +kernel
  have c : (61:ℕ).primeFactors.card = 1 := by decide +kernel
  have e : (65:ℕ).primeFactors.card = 2 := by decide +kernel
  norm_num [shared, other, partNet, counter_members, sum_insert, vec, clock,
    EuclideanSpace.inner_single_left,u,a,b,c,e]

theorem counter_sharedPairs :
    ((members 1409 31 4 ×ˢ members 1409 31 4).filter
      (fun p => p.1 ≠ p.2 ∧ 1 < Nat.gcd p.1 p.2)) = {(55,65),(65,55)} := by
  rw [counter_members]
  decide +kernel

theorem counter_otherOddPairs :
    otherOddPairs 1409 31 4 =
      {(55,59),(55,61),(65,59),(65,61),
       (59,55),(59,65),(61,55),(61,65)} := by
  rw [otherOddPairs, counter_members]
  decide +kernel

/-- No positive shared edge and negative other edge have four distinct
physical endpoints in this packet. -/
theorem counter_no_disjoint_cross_class :
    ∀ p ∈ ((members 1409 31 4 ×ˢ members 1409 31 4).filter
        (fun p => p.1 ≠ p.2 ∧ 1 < Nat.gcd p.1 p.2)),
      ∀ q ∈ otherOddPairs 1409 31 4,
        p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2 := by
  rw [counter_sharedPairs, counter_otherOddPairs]
  decide +kernel

/-- The per-tick contribution to exactLoss is 16 at x=1409,d=31,n=4. -/
theorem counter_exactLoss_contribution :
    (4:ℝ) * (|shared 1409 31 4| + |other 1409 31 4| - |cross 1409 31 4|) = 16 := by
  rw [show cross 1409 31 4 = shared 1409 31 4 + other 1409 31 4 from (pairSplit _ _ _).symm,
      counter_parts.1, counter_parts.2]
  norm_num

/-- Ordered-edge removal with physical reuse can falsely suggest recovery:
one unordered shared edge and one unordered negative-other edge remove two
ordered units each, leaving s=0, o=-4, cross=-4, hence zero residual loss.
The chosen edges {55,65} and {55,59} share physical endpoint 55. -/
theorem reuse_arithmetic :
    (2:ℝ) - 2 = 0 ∧ (-6:ℝ) + 2 = -4 ∧
    (4:ℝ) * (|0| + |-4| - |-4|) = 0 := by
  norm_num

/-- Direct check of a nonzero same-clock factorial-address example:
p=31, y=30, address 19, endpoints 31*323 and 31*385. -/
theorem same_clock_address :
    Wilson59.loc 31 323 = 19 ∧ Wilson59.loc 31 385 = 19 ∧
    10013 ∈ members 47481409 10009 2 ∧
    11935 ∈ members 47481409 10009 2 ∧
    Nat.gcd 10013 11935 = 31 ∧
    inner ℝ (vec 47481409 10009 10013) (vec 47481409 10009 11935) = -1 := by
  have h1 : Wilson59.loc 31 323 = 19 := by
    unfold Wilson59.loc Family58.pos Order58.ord
    decide
  have h2 : Wilson59.loc 31 385 = 19 := by
    unfold Wilson59.loc Family58.pos Order58.ord
    decide
  have m1 : 10013 ∈ members 47481409 10009 2 := by
    simp only [members,S,slow,supp,mem_filter,mem_Icc]
    decide +kernel
  have m2 : 11935 ∈ members 47481409 10009 2 := by
    simp only [members,S,slow,supp,mem_filter,mem_Icc]
    decide +kernel
  have g : Nat.gcd 10013 11935 = 31 := by decide
  have c1 : clock 47481409 10009 10013 = 2 := by decide
  have c2 : clock 47481409 10009 11935 = 2 := by decide
  have u : (10009:ℕ).primeFactors.card = 1 := by decide +kernel
  have a : (10013:ℕ).primeFactors.card = 3 := by decide +kernel
  have b : (11935:ℕ).primeFactors.card = 4 := by decide +kernel
  refine ⟨h1,h2,m1,m2,g,?_⟩
  norm_num [vec,c1,c2,u,a,b,EuclideanSpace.inner_single_left]

end
end Audit60
#print axioms Audit60.counter_members
#print axioms Audit60.counter_parts
#print axioms Audit60.counter_sharedPairs
#print axioms Audit60.counter_otherOddPairs
#print axioms Audit60.counter_no_disjoint_cross_class
#print axioms Audit60.counter_exactLoss_contribution
#print axioms Audit60.reuse_arithmetic
#print axioms Audit60.same_clock_address
