import Mathlib

namespace Causal26

theorem increment (a b u v : ℤ) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    ((a+u)^2 - 4*(b+v)^2) - (a^2 - 4*b^2) =
      (2*a+1)*u - 4*(2*b+1)*v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> ring

theorem endpoint (z p m : ℤ) (hz : |z| = 1) :
    2 * (if z = 1 then p else m) = p + m + z*(p-m) := by
  have h : z = 1 ∨ z = -1 := by simp only [abs_eq_max_neg] at hz; omega
  rcases h with rfl | rfl <;> norm_num <;> ring

theorem ledger (n : ℕ) (E z p m : ℕ → ℤ)
    (unit : ∀ i < n, |z i| = 1)
    (step : ∀ i < n, E (i+1) - E i = if z i = 1 then p i else m i) :
    2*(E n - E 0) = ∑ i ∈ Finset.range n, (p i + m i + z i*(p i-m i)) := by
  rw [← Finset.sum_range_sub E n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [step i h, endpoint _ _ _ (unit i h)]

theorem certificate (n : ℕ) (E z p m : ℕ → ℤ)
    (unit : ∀ i < n, |z i| = 1)
    (step : ∀ i < n, E (i+1) - E i = if z i = 1 then p i else m i) :
    (∑ i ∈ Finset.range n, (p i + m i - |p i-m i|)) ≤ 2*(E n - E 0) := by
  rw [ledger n E z p m unit step]
  apply Finset.sum_le_sum
  intro i hi
  have h := neg_abs_le (z i * (p i - m i))
  rw [abs_mul, unit i (Finset.mem_range.mp hi), one_mul] at h
  linarith

theorem sharing (a b : ℤ) :
    |a| + |b| - |a+b| = if a*b < 0 then 2*min |a| |b| else 0 := by
  simp only [mul_neg_iff, abs_eq_max_neg]
  split <;> omega

end Causal26
#print axioms Causal26.increment
#print axioms Causal26.endpoint
#print axioms Causal26.ledger
#print axioms Causal26.certificate
#print axioms Causal26.sharing
