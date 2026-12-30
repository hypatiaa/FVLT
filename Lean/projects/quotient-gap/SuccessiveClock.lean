import OrientedClock

namespace SuccessiveClock

theorem layer (A B r : ℝ) :
    2*r*(A-(A+B)/2) = r*(A-B) := by ring

theorem complement (A B : ℝ) : (1-B)-(1-A) = A-B := by ring

theorem pair (A B r : ℝ) : 2*(r*A+(r/2)*B) = r*(2*A+B) := by ring

theorem reinforce (a b : ℝ) (h : 0 < a*b) :
    a^2+b^2 < (a+b)^2 := by nlinarith

theorem telescope (m : ℕ) (P : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, (P (i+1)-P i)) = P m-P 0 := by
  simpa using OrientedClock.abel m (fun _ => 1) P

theorem detail (a b : ℝ) :
    a^2+b^2 - (a+b)^2/2 = (a-b)^2/2 := by ring

theorem gain (a e t : ℝ) (he : 0 < e) :
    2*t*a - t^2*e ≤ a^2/e := by
  rw [le_div_iff₀ he]
  nlinarith [sq_nonneg (a-t*e)]

theorem attain (a e : ℝ) (he : 0 < e) :
    2*(a/e)*a - (a/e)^2*e = a^2/e := by
  field_simp
  ring

theorem budget {α : Type} (I : Finset α) (a e : α → ℝ) (D B : ℝ)
    (he : ∀ i ∈ I, 0 < e i)
    (hd : (∑ i ∈ I, e i) ≤ 2*D)
    (hb : (∑ i ∈ I, (a i)^2/e i) ≤ B) :
    |∑ i ∈ I, a i| ≤ D+B/2 := by
  have L (t : ℝ) : 2*t*(∑ i ∈ I, a i) - t^2*(∑ i ∈ I, e i) ≤ B := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun i hi => gain (a i) (e i) t (he i hi)).trans hb
  rw [abs_le]
  constructor <;> linarith [L 1, L (-1)]

end SuccessiveClock
#print axioms SuccessiveClock.layer
#print axioms SuccessiveClock.complement
#print axioms SuccessiveClock.pair
#print axioms SuccessiveClock.reinforce
#print axioms SuccessiveClock.telescope
#print axioms SuccessiveClock.detail
#print axioms SuccessiveClock.gain
#print axioms SuccessiveClock.attain
#print axioms SuccessiveClock.budget
