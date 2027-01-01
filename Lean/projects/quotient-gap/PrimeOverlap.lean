import Mathlib
open Finset
namespace PrimeOverlap

theorem common (p q x y L : ℕ) (lt : x < y) (w : y-x < L)
    (big : L ≤ p*q) (co : p.Coprime q)
    (a : p ∣ x) (b : p ∣ y) (c : q ∣ x) (d : q ∣ y) : False := by
  have h := co.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub b a) (Nat.dvd_sub d c)
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) h)) (w.trans_le big)

theorem path (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem wedge (s : Finset ℕ) (d : ℕ → ℝ) (S : ℝ)
    (nn : ∀ i ∈ s, 0 ≤ d i) :
    2*(∑ i ∈ s, (d i)^2)*|S| ≤ (∑ i ∈ s, d i)*S^2+∑ i ∈ s, (d i)^3 := by
  rw [mul_sum, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (path (d i) |S|) (nn i hi)
  rw [sq_abs] at h
  nlinarith

theorem patterns : (1:ℕ)+6+16+3+38 = 2^6 := by decide

theorem charge (S Q A Y Z : ℝ)
    (e : |S^4-Q| ≤ 6*A*S^2 + 16*Y*|S| + 3*A^2 + 38*Z)
    (h : 2*Y*|S| ≤ A*S^2+Z) :
    |S^4-Q| ≤ S^4/2 + 101*A^2 + 46*Z := by
  nlinarith [sq_nonneg (S^2-14*A)]

theorem weighted (K X : ℝ) (hk : 1 ≤ K) (hx : 0 ≤ X) (cap : X ≤ 8) :
    X^3+3*K*X^2+K^2*X ≤ 712*K^2 := by
  have a := pow_le_pow_left₀ hx cap 3
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx cap 2) (show 0 ≤ K by linarith)
  have c := mul_le_mul_of_nonneg_left cap (sq_nonneg K)
  nlinarith

theorem degree (z d : ℝ) (hz : 0 ≤ z) (hd : 0 ≤ d) (h : d ≤ 8+2*z) :
    d^3 ≤ 2048+32*z^3 := by
  have m := pow_le_pow_left₀ hd h 3
  nlinarith [mul_nonneg (sq_nonneg (z-4)) (show 0 ≤ z+4 by linarith)]

theorem budget (n L K Z : ℝ) (hn : 0 ≤ n) (hl : 0 ≤ L)
    (hk : K^2 ≤ 2*L) (b : Z ≤ 49664*n*L*K^2) :
    Z ≤ 99328*n*L^2 := by
  nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg hn hl)]

theorem transfer (M Q E Z B C : ℝ)
    (e : |M-Q| ≤ M/2+101*E+46*Z) (a : E ≤ 576*B) (b : Z ≤ 99328*B) :
    (Q ≤ C*B → M ≤ (2*C+9254528)*B) ∧ (M ≤ C*B → Q ≤ (3*C/2+4627264)*B) := by
  obtain ⟨lo, hi⟩ := abs_le.mp e
  constructor <;> intro h <;> linarith

theorem multiples (s : Finset ℕ) (M m : ℕ) (hm : 0 < m)
    (h : ∀ x ∈ s, 0 < x ∧ x ≤ M ∧ m ∣ x) : s.card*m ≤ M := by
  have b : s.card ≤ (Icc 1 (M/m)).card := by
    apply card_le_card_of_injOn (fun x => x/m)
    · intro x hx
      obtain ⟨l,r,d⟩ := h x hx
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hm).mpr (by simpa using Nat.le_of_dvd l d),
        Nat.div_le_div_right r⟩
    · intro x hx y hy e
      have a := Nat.div_mul_cancel (h x hx).2.2
      have c := Nat.div_mul_cancel (h y hy).2.2
      change x/m = y/m at e
      rw [e] at a
      exact a.symm.trans c
  apply (Nat.le_div_iff_mul_le hm).mp
  simpa using b

theorem cubeSum (s : Finset ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ s, a i)^3 = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, a i*a j*a k := by
  simp only [mul_assoc, ← mul_sum, ← sum_mul]
  ring

theorem triple (t s : Finset ℕ) (w : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (M K : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
      ∑ x ∈ t, w x i*w x j*w x k ≤ M*(a i*a j*a k +
        (if i=j then K*a i*a k else 0) + (if i=k then K*a i*a j else 0) +
        (if j=k then K*a i*a j else 0) + (if i=j ∧ i=k then K^2*a i else 0))) :
    ∑ x ∈ t, (∑ i ∈ s, w x i)^3 ≤
      M*((∑ i ∈ s, a i)^3 + 3*K*(∑ i ∈ s, a i)^2 + K^2*(∑ i ∈ s, a i)) := by
  simp_rw [cubeSum s (w _)]
  rw [sum_comm]
  refine le_trans (b := ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, M*(a i*a j*a k +
        (if i=j then K*a i*a k else 0) + (if i=k then K*a i*a j else 0) +
        (if j=k then K*a i*a j else 0) + (if i=j ∧ i=k then K^2*a i else 0))) ?_ ?_
  · apply sum_le_sum
    intro i hi
    rw [sum_comm]
    apply sum_le_sum
    intro j hj
    rw [sum_comm]
    exact sum_le_sum (fun k hk => h i hi j hj k hk)
  · simp [← mul_sum, ← sum_mul, ite_and, sum_ite_irrel, sum_add_distrib, mul_assoc]
    ring_nf
    exact le_rfl

theorem incidence (windows sites : Finset ℕ) (cost : ℕ → ℕ → ℝ)
    (d : ℕ → ℝ) (L : ℝ)
    (h : ∀ x ∈ sites, ∑ j ∈ windows, cost j x ≤ L*(d x)^3) :
    ∑ j ∈ windows, ∑ x ∈ sites, cost j x ≤ L*∑ x ∈ sites, (d x)^3 := by
  rw [sum_comm, mul_sum]
  exact sum_le_sum h

theorem collect (s : Finset ℕ) (v q a z : ℕ → ℝ)
    (h : ∀ i ∈ s, |v i-q i| ≤ v i/2+101*(a i)^2+46*z i) :
    |(∑ i ∈ s, v i)-(∑ i ∈ s, q i)| ≤
      (∑ i ∈ s, v i)/2 + 101*(∑ i ∈ s, (a i)^2) + 46*∑ i ∈ s, z i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans (by
    rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum, ← mul_sum]))

theorem star (d : ℝ) :
    12*(d-1)*(d-2)+4*(d-1)*(d-2)*(d-3)=4*d*(d-1)*(d-2) := by ring
end PrimeOverlap
#print axioms PrimeOverlap.common
#print axioms PrimeOverlap.path
#print axioms PrimeOverlap.wedge
#print axioms PrimeOverlap.patterns
#print axioms PrimeOverlap.charge
#print axioms PrimeOverlap.weighted
#print axioms PrimeOverlap.degree
#print axioms PrimeOverlap.budget
#print axioms PrimeOverlap.transfer
#print axioms PrimeOverlap.multiples
#print axioms PrimeOverlap.cubeSum
#print axioms PrimeOverlap.triple
#print axioms PrimeOverlap.incidence
#print axioms PrimeOverlap.collect
#print axioms PrimeOverlap.star
