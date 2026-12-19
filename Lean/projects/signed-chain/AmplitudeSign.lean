import ErgoLink
import ChainWitness
noncomputable section
namespace FVLT.ErgoBounds
open SignedCut.Scales.Dilation
open SignedCut.Scales.Sieve.Gram (K L)
open SignedCut.Scales.Sieve.Gram.Example
set_option maxHeartbeats 8000000

theorem amplitude_sign :
    let a := A 2 7 2
    let l := L 7 2
    let k := K 7 2
    let E := dot 3 a a
    279/100*E < amplitude 3 a l k ∧ amplitude 3 a l k < 280/100*E ∧
    -(4/100)*E < signedResidual 3 a l k / dot 3 k k ∧
    signedResidual 3 a l k / dot 3 k k < -(3/100)*E := by
  norm_num [amplitude, signedResidual, dot, Finset.sum_range_succ,
    a0,l0,k0,a1,l1,k1,a2,l2,k2]

theorem no_counts (n : ℕ) (a l k : ℕ → ℝ) (hq : dot n k k = 0) :
    dot n a (fun t => l t - k t) = dot n a l := by
  have h := abs_dot_le_cauchy n a k
  rw [hq,mul_zero,Real.sqrt_zero] at h
  rw [dot_sub,abs_nonpos_iff.mp h,sub_zero]

end FVLT.ErgoBounds
