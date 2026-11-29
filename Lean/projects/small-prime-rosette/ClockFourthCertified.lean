import ClockFourthCoeffs
import CoreArithmeticBins
import CoreArithmeticPartition
import TailBounds

namespace RosetteSmallPrime.ClockFourth

open Finset Rosette.CoreArithmetic RosetteTail

attribute [local irreducible] period

def ShardValues1000 : Prop := fourthShards (coeffs 1000) = (3507382,8172470)

private theorem numerical_buckets (hc : ShardValues1000) (u : Bool) :
    (if u then (8172470 : ℤ) else 3507382) =
      ∑ n ∈ products (support 1000), (classSum u (coeffs 1000) n)^2 := by
  have h := fourthShards_eq u (coeffs 1000) (products (support 1000))
    (by rw [coeffs1000_eq]; exact table1000_invertible)
    (fun x hx y hy => mem_image.mpr ⟨(x.1,y.1),
      mem_product.mpr ⟨index_in_support hx,index_in_support hy⟩,rfl⟩)
  rw [show fourthShards (coeffs 1000) = _ from hc] at h
  exact h

private theorem numerical_fourth (hc : ShardValues1000) (u : Bool) :
    ∑ n ∈ products (support 1000),
      (coefficient (support 1000)
        (if u then fun d => |mertensCoefficient 1000 d| else mertensCoefficient 1000) n)^2 =
          if u then (8172470 : ℝ) else 3507382 := by
  have h := congrArg (fun k : ℤ => (k : ℝ)) (numerical_buckets hc u).symm
  cases u <;> simpa [classSum,signedBucket_eq_coefficient,unsignedBucket_eq_coefficient] using h

/-- The fourth moment of the squared-magnitude experiment's underlying amplitude. -/
theorem fair_fourth1000_of_shards (hc : ShardValues1000) :
    (∑ t : ZMod (period 1000), ‖clock (support 1000) (frequency 1000)
      (mertensCoefficient 1000) t‖^4) / period 1000 = (3507382 : ℝ) := by
  rw [fair_fourth (by decide : 8 ≤ 1000)]
  exact numerical_fourth hc false

theorem fair_unsigned_fourth1000_of_shards (hc : ShardValues1000) :
    (∑ t : ZMod (period 1000), ‖clock (support 1000) (frequency 1000)
      (fun d => |mertensCoefficient 1000 d|) t‖^4) / period 1000 = (8172470 : ℝ) := by
  have hn : (period 1000 : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (period 1000)
  rw [small_prime_fourth (by decide : 8 ≤ 1000),mul_div_cancel_left₀ _ hn]
  exact numerical_fourth hc true

noncomputable def intensity1000 (t : ZMod (period 1000)) : ℝ :=
  ‖clock (support 1000) (frequency 1000) (mertensCoefficient 1000) t‖^2

theorem fair_mean1000 : mean intensity1000 = 862 := by
  have hn : (period 1000 : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (period 1000)
  rw [mean]
  simp only [intensity1000, ZMod.card, small_prime_second (by decide : 8 ≤ 1000),
    mul_div_cancel_left₀ _ hn, ← energy_eq_sum, energy1000]
  norm_num

/-- Strict fraction of fair ticks where the squared amplitude exceeds 5624. -/
theorem cantelli1000_of_shards (hc : ShardValues1000) : tail intensity1000 5624 ≤ (1382169 : ℝ)/12720491 := by
  have hF : mean (fun t => intensity1000 t ^ 2) = 3507382 := by
    simpa [mean,intensity1000,← pow_mul] using fair_fourth1000_of_shards hc
  have h := cantelli (y := intensity1000) (T := 5624) (by rw [fair_mean1000]; norm_num)
  dsimp only at h
  rw [hF,fair_mean1000] at h
  convert h using 1
  norm_num

end RosetteSmallPrime.ClockFourth
