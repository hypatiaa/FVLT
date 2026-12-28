import Mathlib
open Finset ZMod AddChar
namespace Mask61
noncomputable section
variable {N : ℕ} [NeZero N]
def SameVisible (f g : ZMod N → ℂ) : Prop := ∀ k, k ≠ 0 → dft f k = dft g k
theorem shifts_hide (f : ZMod N → ℂ) (c : ℂ) :
    SameVisible (fun i => f i + c) f ∧
    dft (fun i => f i + c) 0 = dft f 0 + (N:ℂ)*c := by
  constructor
  · intro k hk
    have h : ∑ i : ZMod N, stdAddChar (-k * i) = 0 :=
      sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (neg_ne_zero.mpr hk))
    simp only [neg_mul,mul_comm k] at h
    simp only [dft_apply,smul_eq_mul,mul_add,sum_add_distrib,← sum_mul,h,zero_mul,add_zero]
  · simp [dft_apply_zero,sum_add_distrib,ZMod.card]
theorem recover (f : ZMod N → ℂ) (a : ZMod N) :
    dft f 0 = (N:ℂ) * f a -
      ∑ k ∈ univ.erase (0:ZMod N), stdAddChar (k*a) * dft f k := by
  have h := dft_dft f
  have eq := congrFun h (-a)
  simp only [dft_apply, mul_neg, neg_neg, smul_eq_mul] at eq
  rw [← add_sum_erase _ _ (mem_univ (0:ZMod N))] at eq
  simp only [zero_mul,map_zero_eq_one,one_mul] at eq
  simp only [dft_apply]
  linear_combination eq
theorem anchored {f g : ZMod N → ℂ} (h : SameVisible f g) (a : ZMod N) (ha : f a = g a) :
    dft f 0 = dft g 0 := by
  rw [recover f a,recover g a,ha]
  congr 1
  exact sum_congr rfl (fun i hi => by rw [h i (mem_erase.mp hi).1])
theorem shifted_view (f : ZMod N → ℂ) (t : ZMod N) :
    dft (fun i => stdAddChar (i*t) * f i) t = dft f 0 := by
  rw [dft_apply,dft_apply_zero]
  apply sum_congr rfl
  intro i _
  rw [smul_eq_mul, ← mul_assoc, ← map_add_eq_mul, neg_add_cancel,map_zero_eq_one,one_mul]
#print axioms shifts_hide
#print axioms recover
#print axioms anchored
#print axioms shifted_view
end
end Mask61
