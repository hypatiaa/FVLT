import Mathlib

namespace Walk16

theorem integer_support (n k : ℤ) :
    (2*k+1)*n - k*(k+1) ≤ n^2 := by
  rcases le_or_gt n k with h | h
  · nlinarith [mul_nonneg (show 0 ≤ k-n by omega) (show 0 ≤ k+1-n by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ n-k by omega) (show 0 ≤ n-k-1 by omega)]

theorem bin_bound {ι : Type} (S : Finset ι) (n : ι → ℤ) (k : ℤ) :
    (2*k+1)*(∑ i ∈ S, n i) - S.card*k*(k+1) ≤ ∑ i ∈ S, (n i)^2 := by
  have h := Finset.sum_le_sum (s := S) fun i _ => integer_support (n i) k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  simpa [mul_assoc] using h

theorem budget {ι : Type} (S : Finset ι) (n : ι → ℤ) (k T D : ℤ)
    (hk : 0 ≤ k) (ht : T ≤ ∑ i ∈ S, n i)
    (hd : D ≤ (2*k+1)*T - S.card*k*(k+1)) :
    D ≤ ∑ i ∈ S, (n i)^2 := by
  apply le_trans _ (bin_bound S n k)
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*k+1 by omega)
  linarith

theorem interval_support (d f g e n X : ℕ) (h : d ≤ f) (hh : f ≤ g)
    (a : n*g*e ≤ X) (b : X < (n+1)*d*e) :
    n*f*e ≤ X ∧ X < (n+1)*f*e := by
  constructor
  · exact le_trans (by gcongr) a
  · exact lt_of_lt_of_le b (by gcongr)

theorem jump_cost (a b : ℤ) (ha : |a| ≤ 16) (hb : 32 < |b|) :
    17 ≤ |b-a| := by
  have h := abs_add_le (b-a) a
  rw [sub_add_cancel] at h
  omega

theorem weighted_identity {ι : Type} (S : Finset ι) (n k : ι → ℤ) :
    (∑ i ∈ S, (n i)^2) =
    (∑ i ∈ S, ((2*k i+1)*n i - k i*(k i+1))) +
    ∑ i ∈ S, (n i - k i)*(n i - k i - 1) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem weighted_test {ι : Type} (S : Finset ι) (n k : ι → ℤ) (D : ℤ)
    (h : D ≤ ∑ i ∈ S, ((2*k i+1)*n i - k i*(k i+1))) :
    D ≤ ∑ i ∈ S, (n i)^2 := by
  exact h.trans (Finset.sum_le_sum fun i _ => integer_support _ _)

theorem floor_choice (D T k b : ℤ) (hd : 0 ≤ D) (hl : k*D ≤ T) (hu : T ≤ (k+1)*D) :
    (2*b+1)*T - D*b*(b+1) ≤ (2*k+1)*T - D*k*(k+1) := by
  rcases lt_trichotomy b k with h | h | h
  · have ha : 0 ≤ 2*T - D*(k+b+1) := by
      nlinarith [mul_le_mul_of_nonneg_left (show k+b+1 ≤ 2*k by omega) hd]
    nlinarith [mul_nonneg (show 0 ≤ k-b by omega) ha]
  · subst b
    exact le_rfl
  · have ha : 0 ≤ D*(k+b+1) - 2*T := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2*(k+1) ≤ k+b+1 by omega) hd]
    nlinarith [mul_nonneg (show 0 ≤ b-k by omega) ha]

end Walk16

#print axioms Walk16.weighted_identity
#print axioms Walk16.weighted_test
#print axioms Walk16.floor_choice

#print axioms Walk16.integer_support
#print axioms Walk16.bin_bound
#print axioms Walk16.budget
#print axioms Walk16.interval_support
#print axioms Walk16.jump_cost
