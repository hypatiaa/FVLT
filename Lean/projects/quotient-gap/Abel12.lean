import Mathlib
open Finset
namespace Abel12
def F (n : ℕ) : ℤ := ((n+5)/6 + (n+1)/6 : ℕ)
def R (n : ℕ) : ℤ := 2*(n:ℤ)+1-12*(F n-F (n/2))
lemma period (n : ℕ) : R (n+12) = R n := by unfold R F; omega
lemma reflect (i : ℕ) (h : i < 12) : R (11-i) = -R i := by
  interval_cases i <;> decide
def P (n : ℕ) : ℤ := ∑ j ∈ range (n+1), R j
theorem abel (T : ℕ → ℤ) (c : ℤ) (k : ℕ) :
    (∑ i ∈ range (k+1), (P i-c)*(T i-T (i+1))) =
    (∑ i ∈ range (k+1), R i*T i) - c*T 0 - (P k-c)*T (k+1) := by
  induction k with
  | zero => simp [P]; ring
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => R i*T i) (k+1)]
    have step : P (k+1) = P k + R (k+1) := by unfold P; rw [sum_range_succ]
    rw [step];ring
theorem paired (b i : ℕ) (h : i < 12) (T : ℕ → ℤ) :
    R (12*b+i)*T (12*b+i) + R (12*b+(11-i))*T (12*b+(11-i)) =
    R i*(T (12*b+i)-T (12*b+(11-i))) := by
  have per (j : ℕ) : R (12*b+j) = R j := by
    induction b with
    | zero => simp
    | succ b ih => rw [show 12*(b+1)+j = 12*b+j+12 by omega,period,ih]
  rw [per, per (11-i), reflect i h]; ring
#print axioms abel
#print axioms paired
end Abel12
