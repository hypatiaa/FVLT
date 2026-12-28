import Mathlib

theorem squeeze_edge (q j m : ℕ) (h : j*j < q) (hm : 0 < m)
    (he : (q+j)*(q+j)/m = q) : m = q+2*j := by
  have hlo := (Nat.le_div_iff_mul_le hm).mp (le_of_eq he.symm)
  have hhi := (Nat.div_lt_iff_lt_mul hm).mp (show (q+j)*(q+j)/m < q+1 by omega)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h'|h'
  · have hs : 2*j ≤ j*j+1 := by
      have ht : 2*(j:ℤ) ≤ (j:ℤ)*j+1 := by nlinarith [sq_nonneg ((j:ℤ)-1)]
      exact_mod_cast ht
    nlinarith [Nat.mul_le_mul_left (q+1) (show m+1 ≤ q+2*j by omega)]
  · nlinarith [Nat.mul_le_mul_left q (show q+2*j+1 ≤ m by omega)]

theorem edge_odd (q j m : ℕ) (h : j*j < q) (hm : 0 < m)
    (he : (q+j)*(q+j)/m = q) (ho : m%2=1) : q%2=1 := by
  have := squeeze_edge q j m h hm he
  omega

theorem mirror_exclusion (b i : ℕ) (_hi : i ≤ 5)
    (h : (12*b+i)%2=1) : (12*b+11-i)%2=0 := by omega
#print axioms squeeze_edge
#print axioms edge_odd
#print axioms mirror_exclusion
