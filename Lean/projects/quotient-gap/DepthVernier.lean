import Mathlib

namespace DepthVernier

theorem splitForm (a b c : ℤ) :
    (a+b)+(b+c) = a+2*b+c := by ring

theorem phase (a b c : ℤ) :
    (a+2*b+c) - (a-2*b+c) = 4*b := by ring

theorem adjacent (j k : ℕ) :
    (j < k ∧ k-j = 1) ↔ k = j+1 := by omega

theorem separate (j k L : ℕ) (hj : j < k) :
    (k-j > L) ↔ j < k-L := by omega

theorem prefixGap (b x y : ℤ) (hx : |x| ≤ b) (hy : |y| ≤ b) :
    |x-y| ≤ 2*b := by
  simp only [abs_le] at *
  omega

theorem oneList (b x y t : ℤ) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (ht : |t| ≤ 2*b) : |x-y+t| ≤ 4*b := by
  have := prefixGap b x y hx hy
  simp only [abs_le] at *
  omega

theorem three (a b c q : ℤ) (ha : |a| ≤ 4*q) (hb : |b| ≤ 4*q)
    (hc : |c| ≤ 4*q) : |a+b+c| ≤ 12*q := by
  simp only [abs_le] at *
  omega

theorem cross (I : Finset ℕ) (f : ℕ → ℤ) (b : ℤ)
    (h : ∀ d ∈ I, |f d| ≤ 12*b) :
    |∑ d ∈ I, f d| ≤ 12*b*I.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ I, 12*b := Finset.sum_le_sum h
    _ = _ := by simp [mul_comm]

theorem dyadic (m : ℕ) :
    (∑ j ∈ Finset.range m, (2:ℤ)^j) = 2^m-1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem column (f : ℕ → ℤ) (m : ℕ) (R : ℤ)
    (h : ∀ j < m, |f j| ≤ 12*2^j*R) :
    (∑ j ∈ Finset.range m, 2*|f j|) ≤ 24*(2^m-1)*R := by
  calc
    _ ≤ ∑ j ∈ Finset.range m, 24*2^j*R := by
      apply Finset.sum_le_sum
      intro i hi
      have := h i (Finset.mem_range.mp hi)
      linarith
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, dyadic]

theorem lag (k L : ℕ) (R : ℤ) (hr : 0 ≤ R) :
    2^L*(24*(2^(k-L)-1)*R) ≤ 24*2^k*R := by
  by_cases h : L ≤ k
  · have e : (2:ℤ)^L*2^(k-L) = 2^k := by rw [← pow_add, Nat.add_sub_of_le h]
    rw [← e]
    nlinarith [mul_nonneg (show (0:ℤ) ≤ 2^L by positivity) hr]
  · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ L)]
    simp
    positivity

theorem sumLag (I : Finset ℕ) (F G : ℕ → ℤ) (L : ℕ)
    (h : ∀ k ∈ I, 2^L * F k ≤ 24 * G k) :
    2^L * (∑ k ∈ I, F k) ≤ 24 * ∑ k ∈ I, G k := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem cutoff (s F G D : ℤ) (hs : 0 < s)
    (hf : s*F ≤ 24*G) (hg : G ≤ s*D) : F ≤ 24*D := by
  apply le_of_mul_le_mul_left _ hs
  linarith

theorem moment (b N P : ℤ) :
    2*(b*(N-2*P)*b) = b^2*N + (b^2*N-(2*b)^2*P) := by ring

theorem transfer (W A D : ℤ) (h : |W-A| ≤ 24*D) :
    |W| ≤ |A|+24*D ∧ |A| ≤ |W|+24*D := by
  simp only [abs_le] at h
  simp only [abs_eq_max_neg]
  omega

theorem contrast (b : ℤ) :
    2*b^2 + b^2 - 2*b*b = b^2 := by ring

theorem dominant (W b D : ℤ) (h : |W-b^2| ≤ 36*D) :
    b^2 - 36*D ≤ W := by
  simp only [abs_le] at h
  omega

theorem oddLag (s t : ℤ) :
    (s+t)-(s-t) = 2*t := by ring

end DepthVernier

#print axioms DepthVernier.splitForm
#print axioms DepthVernier.phase
#print axioms DepthVernier.adjacent
#print axioms DepthVernier.separate
#print axioms DepthVernier.prefixGap
#print axioms DepthVernier.oneList
#print axioms DepthVernier.three
#print axioms DepthVernier.cross
#print axioms DepthVernier.dyadic
#print axioms DepthVernier.column
#print axioms DepthVernier.lag
#print axioms DepthVernier.sumLag
#print axioms DepthVernier.cutoff
#print axioms DepthVernier.moment
#print axioms DepthVernier.transfer
#print axioms DepthVernier.contrast
#print axioms DepthVernier.dominant
#print axioms DepthVernier.oddLag
