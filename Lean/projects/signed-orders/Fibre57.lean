import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Basic.Complex.Basic
open Finset
namespace Fibre57
theorem per_residue {p W : ℕ} (hp : p.Prime) (hw : 0 < W)
    {z : ℂ} (hz : IsPrimitiveRoot z (p*W)) (r : ℕ) :
    (∑ k ∈ range p with ¬ p ∣ r+k*W, z^(r+k*W)) =
      -(∑ k ∈ range p with p ∣ r+k*W, z^(r+k*W)) := by
  have h : IsPrimitiveRoot (z^W) p :=
    IsPrimitiveRoot.pow (Nat.mul_pos hp.pos hw) hz (Nat.mul_comm p W)
  rw [eq_neg_iff_add_eq_zero, add_comm, sum_filter_add_sum_filter_not]
  simp_rw [pow_add, Nat.mul_comm _ W, pow_mul]
  rw [← mul_sum, h.geom_sum_eq_zero hp.one_lt, mul_zero]
#print axioms per_residue
end Fibre57
