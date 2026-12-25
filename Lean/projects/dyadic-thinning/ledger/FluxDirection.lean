import FluxBound
open Finset
namespace SignedBalance
def mixed (m a d : V) := dot m a - dot m d - dot a d
theorem costs (m a d : V) :
    E (m+a-d) = E m + E a + E d + 2*mixed m a d := by
  unfold E mixed dot
  simp only [mul_sub,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Pi.add_apply]
  ring
theorem mixedCriterion (m a d : V) :
    E (m+a-d) ≤ E m + E a + E d ↔ mixed m a d ≤ 0 := by
  rw [costs]; omega
theorem directional (v m a d : V) :
    mag (v+(m+a-d)) ≤ mag (v+m) + mag (a-d) ∧
    mag (v+m) + mag (a-d) ≤ mag v + K m a d := by
  constructor
  · rw [show v+(m+a-d) = (v+m)+(a-d) by abel]
    exact triangle _ _
  · have e := triangle a (-d)
    rw [negMag,← sub_eq_add_neg] at e
    unfold K
    linarith [triangle v m]
theorem directionalBound (v m a d : V) (u : ℕ)
    (h : mag (v+m) + mag (a-d) ≤ Real.sqrt u) :
    E (v+(m+a-d)) ≤ (u:ℤ) := by
  have b := (directional v m a d).1.trans h
  have z := (Real.sqrt_le_sqrt_iff (show (0:ℝ) ≤ u by positivity)).mp b
  exact_mod_cast z
theorem noRecovery (v m a d : V) (u : ℕ)
    (h : mag v + K m a d ≤ Real.sqrt u) : E v ≤ (u:ℤ) := by
  have p (x : V) : 0 ≤ mag x := Real.sqrt_nonneg _
  have b : mag v ≤ Real.sqrt u := by unfold K at h;linarith [p m,p a,p d]
  have z := (Real.sqrt_le_sqrt_iff (show (0:ℝ) ≤ u by positivity)).mp b
  exact_mod_cast z
#print axioms costs
#print axioms mixedCriterion
#print axioms directional
#print axioms directionalBound
#print axioms noRecovery
end SignedBalance
