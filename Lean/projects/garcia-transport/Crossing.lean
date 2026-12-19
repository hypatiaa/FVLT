import Coupling
import GarciaPairs
namespace AtlasPairs
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

theorem crossing_below35 (d a b : ℕ) (z : ℕ × ℕ)
    (hab : a < b) (hb : b < 35) (hr : b < 2*a)
    (ha6 : a.Coprime 6) (hb6 : b.Coprime 6)
    (ha : Squarefree a) (hb' : Squarefree b) (hd : Squarefree d)
    (hda : d.Coprime a) (hdb : d.Coprime b)
    (flip : pairWeight z = -pairWeight (d*a,d*b)) :
    pairWeight z = -2 := by
  have h := (common_factor_sign d a b hd hda hdb).trans
    (signs_below_35 a b hab hb hr ha6 hb6 ha hb')
  have e : (μ (d*a) : ℝ) * μ (d*b) = 1 := by exact_mod_cast h
  rw [flip]
  simp only [pairWeight, mul_assoc, e, mul_one]

set_option maxHeartbeats 2000000 in
theorem positive_crossing :
    (21451,39515) ∈ actualPairs 42875 35 ∧
    (21491,39515) ∈ highPairs 42875 35 ∧
    pairWeight (21451,39515) = -2 ∧ pairWeight (21491,39515) = 2 := by
  have h : μ 21451 * μ 39515 = -1 := by
    exact (common_factor_sign 1129 19 35
      ((Nat.prime_iff.mp (by norm_num : Nat.Prime 1129)).squarefree) (by decide) (by decide)).trans first_opposing_pair
  have e : (μ 21451 : ℝ) * μ 39515 = -1 := by exact_mod_cast h
  have p : μ 21451 = 1 := by
    rw [show 21451 = 1129*19 by decide,
      isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 1129 19),
      moebius_apply_prime (by norm_num : Nat.Prime 1129),
      moebius_apply_prime (by norm_num : Nat.Prime 19)]
    norm_num
  rw [p,one_mul] at h
  refine ⟨?_,?_,?_,?_⟩
  · simp only [actualPairs, mem_filter, mem_product, mem_Icc]
    decide
  · simp only [highPairs, denominatorBand, mem_filter, mem_product, mem_Icc]
    decide
  · simp only [pairWeight, mul_assoc, e, mul_neg_one]
  · simp only [pairWeight, h, moebius_apply_prime (by norm_num : Nat.Prime 21491)]
    norm_num
end AtlasPairs

