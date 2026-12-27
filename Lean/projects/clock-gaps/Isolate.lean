import Mathlib
open Finset
namespace Isolate

def Edge (r e : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
  3 < p ∧ 3 < q ∧ p ≠ q ∧ r ≠ p ∧ r ≠ q ∧ e = p*q

theorem adjacent {A r p q : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (a : 3 < p) (b : 3 < q) (u : p ≠ q)
    (h : 0 < A/r) (eq : A/r = A/(p*q)) : Edge r (p*q) := by
  have small : p*q < 2*r := by
    have l := Nat.div_mul_le_self A (p*q)
    rw [← eq] at l
    have t := (Nat.div_lt_iff_lt_mul hr.pos).mp (Nat.lt_succ_self (A/r))
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (A/r))
    nlinarith [Nat.mul_le_mul_right r (show 1 ≤ A/r from h)]
  exact ⟨p,q,hp,hq,a,b,u,by rintro rfl; nlinarith,by rintro rfl; nlinarith,rfl⟩

theorem separation {A : ℕ} (s : Finset ℕ)
    (clk : ∀ r ∈ s, ∀ e ∈ s, 0 < A/r ∧ A/r = A/e)
    (iso : ∀ r ∈ s, ∀ e ∈ s, r.Prime → 3 < r → ¬ Edge r e) :
    (∀ r ∈ s, ¬(r.Prime ∧ 3 < r)) ∨
    (∀ p q : ℕ, p*q ∈ s → p.Prime → q.Prime → 3 < p → 3 < q → p ≠ q → False) := by
  by_cases h : ∀ r ∈ s, ¬(r.Prime ∧ 3 < r)
  · exact Or.inl h
  push Not at h
  obtain ⟨r,rs,hr,ar⟩ := h
  right
  intro p q pq hp hq a b u
  obtain ⟨v,w⟩ := clk r rs _ pq
  exact iso r rs _ pq hr ar (adjacent hr hp hq a b u v w)

-- P primes, Q semiprimes, H all higher layers, t their signed sum.
theorem mass {P Q H t : ℝ} (sep : P=0 ∨ Q=0) (cap : |t| ≤ H) :
    (P+Q+H)^2 ≤ 2*(Q-P+t)^2 + 8*H^2 := by
  have v : t^2 ≤ H^2 := by simpa using pow_le_pow_left₀ (abs_nonneg t) cap 2
  rcases sep with a|a
  · subst P
    nlinarith [sq_nonneg (Q+2*t-H),sq_nonneg (H+t)]
  · subst Q
    nlinarith [sq_nonneg (P-2*t-H),sq_nonneg (H-t)]

theorem necessary {ι : Type} (s : Finset ι) (n P Q H t : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ n i)
    (sep : ∀ i ∈ s, P i=0 ∨ Q i=0) (cap : ∀ i ∈ s, |t i| ≤ H i)
    (save : 4*(∑ i ∈ s, n i*(Q i-P i+t i)^2) ≤ ∑ i ∈ s, n i*(P i+Q i+H i)^2) :
    (∑ i ∈ s, n i*(P i+Q i+H i)^2) ≤ 16*(∑ i ∈ s, n i*H i^2) := by
  have h : (∑ i ∈ s, n i*(P i+Q i+H i)^2) ≤
      2*(∑ i ∈ s, n i*(Q i-P i+t i)^2) + 8*(∑ i ∈ s, n i*H i^2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith [mul_le_mul_of_nonneg_left (mass (sep i hi) (cap i hi)) (pos i hi)]
  linarith
#print axioms separation
#print axioms necessary

theorem floorBound {ι : Type} (s : Finset ι) (n P Q H t : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ n i)
    (sep : ∀ i ∈ s, P i=0 ∨ Q i=0) (cap : ∀ i ∈ s, |t i| ≤ H i) :
    (∑ i ∈ s, n i*(max 0 (P i+Q i-H i))^2) ≤
      ∑ i ∈ s, n i*(Q i-P i+t i)^2 := by
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pos i hi)
  have h := abs_le.mp (cap i hi)
  have a : max 0 (P i+Q i-H i) ≤ |Q i-P i+t i| := by
    refine max_le (abs_nonneg _) ?_
    rcases sep i hi with e|e
    · linarith [le_abs_self (Q i-P i+t i)]
    · linarith [neg_le_abs (Q i-P i+t i)]
  simpa using pow_le_pow_left₀ (le_max_left 0 _) a 2
#print axioms floorBound
end Isolate
