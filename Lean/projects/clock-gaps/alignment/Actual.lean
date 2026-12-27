import Margin
import PrimeGate
open Finset ArithmeticFunction Ratio38
namespace Actual
def E (u t : ℕ) := edge (decide u.Prime) (decide (u+t).Prime) (moebius u) (moebius (u+t))
def A (s : Finset ℕ) (t : ℕ) := ∑ u ∈ s, (E u t).1
def D (s : Finset ℕ) (t : ℕ) := ∑ u ∈ s, (E u t).2

def PP (s : Finset ℕ) (t : ℕ) : ℤ :=
  ∑ u ∈ s, if u.Prime ∧ (u+t).Prime then 1 else 0
def PC (s : Finset ℕ) (t : ℕ) : ℤ :=
  ∑ u ∈ s, if (u.Prime ↔ (u+t).Prime) then 0 else moebius u * moebius (u+t)
def CC (s : Finset ℕ) (t : ℕ) : ℤ :=
  ∑ u ∈ s, if ¬u.Prime ∧ ¬(u+t).Prime then moebius u * moebius (u+t) else 0

theorem components (s : Finset ℕ) (t : ℕ) :
    A s t = PC s t + 2 * PP s t ∧ D s t = CC s t - PP s t := by
  unfold A D PC PP CC E
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro u _ <;>
    by_cases h : u.Prime <;> by_cases k : (u+t).Prime <;> simp [edge, h, k]

theorem identity (s : Finset ℕ) (t : ℕ) :
    A s t + D s t = ∑ u ∈ s, moebius u * moebius (u+t) := by
  unfold A D E
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => (primeRead _ _ _ _ ?_ ?_).2
  all_goals exact fun h => moebius_apply_prime (of_decide_eq_true h)

theorem logarithmic (s : Finset ℕ) (t : ℕ) (z : ℝ) (hz : 1 ≤ z)
    (band : ∀ u ∈ s, z ≤ (u : ℝ) ∧ ((u+t : ℕ) : ℝ) ≤ 2*z) :
    |(A s t : ℝ)| * Real.log z ≤ 4 * Real.log 4 * z := by
  have h := PrimeGate.primeError s t (fun n => (moebius n : ℝ)) z hz band
    (fun u => by exact_mod_cast (abs_moebius_le_one (n := u)))
  have eq : A s t = -(∑ u ∈ s with u.Prime, moebius (u+t)) -
      (∑ u ∈ s with (u+t).Prime, moebius u) := by
    unfold A E
    rw [sum_filter, sum_filter, ← sum_neg_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    rw [(primeRead _ _ _ _ (fun h => moebius_apply_prime (of_decide_eq_true h))
      (fun h => moebius_apply_prime (of_decide_eq_true h))).1]
    simp [sub_eq_add_neg, add_comm]
  rw [eq]
  push_cast
  exact h

theorem boundary (s : Finset ℕ) (L g t Y G : ℕ) (hL : 0 < L) (hg : 0 < g)
    (hG : 0 < G) (cop : Nat.Coprime g L)
    (band : ∀ u ∈ s, Y ≤ g*u ∧ g*u < 2*Y)
    (same : ∀ u ∈ s, g*u/L = (g*u+g*t)/L)
    (odd : ∀ u ∈ s, (g*u%L)%2 = 1)
    (large : 6*g*L ≤ Y) (margin : 2*G*(L-g*t) ≤ L) :
    |A s t| + |D s t| ≤ (↑(Y/(G*g)) : ℤ) := by
  exact edgeBudget s L g t Y G hL hg cop band same odd moebius
    (fun n => decide n.Prime) (fun _ => abs_moebius_le_one)
    (narrowEnough L g t Y G hL hg hG large margin)
#print axioms components
#print axioms identity
#print axioms logarithmic
#print axioms boundary
end Actual
