import Mathlib
open Finset
namespace PrimeBlock

theorem spacing (r u : ℝ) (hr : 0 ≤ r) (gap : r ≤ 1+u) (hu : 1 ≤ u) :
    r*(r-1) ≤ 2*u^2 := by
  nlinarith [mul_le_mul_of_nonneg_left gap hr, mul_le_mul_of_nonneg_right gap (by linarith : 0 ≤ u)]

theorem cap (L P E : ℝ) (hl : 0 ≤ L) (packing : P ≤ 8*L+2*L^2*E)
    (primes : L*E ≤ 8) : P ≤ 24*L := by
  nlinarith [mul_le_mul_of_nonneg_left primes hl]

theorem append (S P T D x : ℝ) :
    (S+x)^4-6*(P+x^2)*(S+x)^2+3*(P+x^2)^2+8*(T+x^3)*(S+x)-6*(D+x^4)
    = S^4-6*P*S^2+3*P^2+8*T*S-6*D+4*x*(S^3-3*P*S+2*T) := by ring

theorem cubic (s : Finset ℕ) (v : ℕ → ℝ) (x : ℝ) :
    |8*(∑ i ∈ s, (v i)^3)*x| ≤ 4*(∑ i ∈ s, (v i)^2)*x^2+4*(∑ i ∈ s, (v i)^4) := by
  rw [mul_sum, sum_mul, mul_sum, sum_mul, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v i*x+(v i)^2)], by nlinarith [sq_nonneg (v i*x-(v i)^2)]⟩

theorem diagonal (s : Finset ℕ) (v : ℕ → ℝ) :
    ∑ i ∈ s, (v i)^4 ≤ (∑ i ∈ s, (v i)^2)^2 := by
  rw [sq, sum_mul]
  apply sum_le_sum
  intro i hi
  have a := single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg (v j)) hi
  nlinarith [mul_le_mul_of_nonneg_left a (sq_nonneg (v i))]

theorem compare (S P T D Q : ℝ) (e : Q=S^4-6*P*S^2+3*P^2+8*T*S-6*D)
    (d : D ≤ P^2)
    (c : |8*T*S| ≤ 4*P*S^2+4*D) :
    S^4/2-57*P^2 ≤ Q ∧ Q ≤ S^4+3*P^2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp c
  constructor <;> nlinarith [sq_nonneg (S^2-10*P)]

theorem transfer (M Q B E C : ℝ) (budget : E ≤ 576*B)
    (lo : M/2-57*E ≤ Q) (hi : Q ≤ M+3*E) :
    (Q ≤ C*B → M ≤ (2*C+65664)*B) ∧ (M ≤ C*B → Q ≤ (C+1728)*B) := by
  constructor <;> intro h <;> nlinarith

theorem clipped (s : Finset ℕ) (S P Q : ℕ → ℝ)
    (bound : ∀ i ∈ s, (S i)^4/2-57*(P i)^2 ≤ Q i) :
    ∑ i ∈ s, max (Q i) 0 ≤ (∑ i ∈ s, Q i) + 57*∑ i ∈ s, (P i)^2 := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  exact max_le (le_add_of_nonneg_right (by positivity))
    (by linarith [bound i hi, show 0 ≤ (S i)^4 by positivity])

theorem tail (S P Q : ℝ) (lo : S^4/2-57*P^2 ≤ Q)
    (hp : 0 ≤ P) (large : 16*P ≤ S^2) : S^4 ≤ 4*Q := by
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 16*P) large 2, sq_nonneg P]

theorem reverseTail (S P Q : ℝ) (hi : Q ≤ S^4+3*P^2)
    (small : S^2 ≤ 16*P) : Q ≤ 259*P^2 := by
  nlinarith [pow_le_pow_left₀ (sq_nonneg S) small 2]

theorem disjoint (a b L : ℕ) (lt : a < b) (eq : a % L = b % L) :
    a + L ≤ b := by
  have ha := Nat.mod_add_div a L
  have hb := Nat.mod_add_div b L
  have h : a/L < b/L := by
    by_contra! hn
    have := Nat.mul_le_mul_left L hn
    omega
  have t := Nat.mul_le_mul_left L h
  rw [Nat.mul_succ] at t
  omega

theorem packing (s : Finset ℕ) (L : ℕ) (hl : 0 < L) (w : ℕ → ℝ) (C : ℝ)
    (cap : ∀ t : Finset ℕ, t ⊆ s → (∀ a ∈ t, ∀ b ∈ t, a < b → a+L ≤ b) →
      ∑ i ∈ t, w i ≤ C) : ∑ i ∈ s, w i ≤ (L : ℝ)*C := by
  have e := sum_fiberwise_of_maps_to (s := s) (t := range L) (g := fun i => i % L)
    (fun i _ => mem_range.mpr (Nat.mod_lt i hl)) w
  rw [← e]
  have z : (∑ _i ∈ range L, C) = (L : ℝ)*C := by simp
  rw [← z]
  refine sum_le_sum fun j _ => cap _ (filter_subset _ _) ?_
  intro a ha b hb lt
  exact disjoint a b L lt ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem grid (s : Finset ℕ) (L : ℝ) (V W : ℕ → ℝ) (n C : ℝ)
    (car : (s.card : ℝ) ≤ n)
    (localCap : ∀ i ∈ s, V i ≤ 4*W i + 147456*L^2)
    (packs : ∑ i ∈ s, W i ≤ L*(C*n*L)) :
    ∑ i ∈ s, V i ≤ (4*C+147456)*n*L^2 := by
  refine (sum_le_sum localCap).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right car (sq_nonneg L)]
end PrimeBlock
#print axioms PrimeBlock.spacing
#print axioms PrimeBlock.cap
#print axioms PrimeBlock.append
#print axioms PrimeBlock.cubic
#print axioms PrimeBlock.diagonal
#print axioms PrimeBlock.compare
#print axioms PrimeBlock.transfer
#print axioms PrimeBlock.clipped
#print axioms PrimeBlock.tail
#print axioms PrimeBlock.reverseTail
#print axioms PrimeBlock.disjoint
#print axioms PrimeBlock.packing
#print axioms PrimeBlock.grid
