import LocalRound

namespace PhysicalFold

theorem split (a b c : ℝ) (h : a+b+c = 1) :
    (a+b)/2-1/3 = (-1/2)*(c-1/3) := by linarith

theorem shift (j : ℕ) (x : ℝ) :
    (2:ℝ)^j*(x+3/2^j) = 2^j*x+3 := by
  rw [mul_add, mul_div_cancel₀ _ (by positivity)]

theorem fold (H : ℝ → ℝ) (A : ℕ → ℝ → ℝ)
    (h : ∀ x, H x + H (x+3) + H (2*x+3) = 1)
    (a : ∀ x, A 0 x = H x)
    (b : ∀ j x, A (j+1) x = (A j x + A j (x+3/2^j))/2)
    (j : ℕ) (x : ℝ) :
    A j x-1/3 = (-1/2:ℝ)^j*(H (2^j*x+3*(2^j-1))-1/3) := by
  induction j generalizing x with
  | zero => simp [a]
  | succ j ih =>
    have i := ih x
    have k := ih (x+3/2^j)
    rw [shift, show (2:ℝ)^j*x+3+3*(2^j-1) = 2^j*x+3*(2^j-1)+3 by ring] at k
    have t := split _ _ _ (h (2^j*x+3*(2^j-1)))
    rw [b, pow_succ, pow_succ,
      show (2:ℝ)^j*2*x+3*(2^j*2-1) = 2*(2^j*x+3*(2^j-1))+3 by ring]
    linear_combination i/2 + k/2 + (-1/2:ℝ)^j*t

theorem digit (a b c r : ℝ) (h : a+b+c = 1) :
    r*(a-1/3)-(-r/2)*(c-1/3) = r*(a-b)/2 := by
  linear_combination r/2*h

theorem loss (a b c : ℝ) (h : a+b+c = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a-b| ≤ 1-c := by
  rw [abs_le]
  constructor <;> linarith

theorem tail (P M D R n : ℝ) (h : |P-M/3| ≤ 2*D^2/3)
    (hd : 0 ≤ D) (hn : D ≤ n) (hr : n ≤ R) (hp : 0 < R) :
    |(P-M/3)/R| ≤ 2*n/3 := by
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  nlinarith

theorem transfer (W S P M n C : ℝ) (h : W = M+P+S)
    (hp : |P-M/3| ≤ 2*n/3) (hs : |4*M/3+S| ≤ C*n) :
    |W| ≤ (C+2/3)*n := by
  rw [abs_le] at *
  constructor <;> linarith

end PhysicalFold
#print axioms PhysicalFold.split
#print axioms PhysicalFold.shift
#print axioms PhysicalFold.fold
#print axioms PhysicalFold.digit
#print axioms PhysicalFold.loss
#print axioms PhysicalFold.tail
#print axioms PhysicalFold.transfer
