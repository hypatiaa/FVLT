import GramLift

namespace GramRound

/-- In each block of length six the admissible offsets 1 and 5 cover the block. -/
theorem near {z : ℝ} (hz : 0 ≤ z) :
    ∃ a : ℕ, 0 < a ∧ a.Coprime 6 ∧ |(a : ℝ) - z| ≤ 2 := by
  let q := ⌊z / 6⌋₊
  have lo : (q : ℝ) ≤ z / 6 := Nat.floor_le (by positivity)
  have hi : z / 6 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases h : z ≤ 6 * (q : ℝ) + 3
  · refine ⟨6*q+1, by omega, ?_, ?_⟩
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show (6*q+1)%6=1 by omega]
      decide
    · push_cast
      rw [abs_le]
      constructor <;> linarith
  · refine ⟨6*q+5, by omega, ?_, ?_⟩
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show (6*q+5)%6=5 by omega]
      decide
    · push_cast
      rw [abs_le]
      constructor <;> linarith

theorem relative {z : ℝ} {a : ℕ} (hz : 4 ≤ z) (ha : |(a : ℝ) - z| ≤ 2) :
    |z / a - 1| ≤ 4 / z := by
  have h := abs_le.mp ha
  have ap : 0 < (a : ℝ) := by linarith
  have zp : 0 < z := by linarith
  rw [div_sub_one ap.ne',abs_div,abs_of_pos ap,abs_sub_comm]
  exact (div_le_div_iff₀ ap zp).mpr
    ((mul_le_mul_of_nonneg_right ha zp.le).trans (by linarith))

/-- Put z=n/X. If z has two units of headroom, the rounded dilation is small. -/
theorem scale (n : ℕ) (X : ℝ) (h : 4 ≤ (n : ℝ) / X)
    (hcap : (n : ℝ) / X + 2 ≤ Real.sqrt n) :
    ∃ a : ℕ, 0 < a ∧ a.Coprime 6 ∧ (a : ℝ) ≤ Real.sqrt n ∧
      |(a : ℝ) - (n : ℝ) / X| ≤ 2 ∧
      |(n : ℝ) / a / X - 1| ≤ 4 / ((n : ℝ) / X) := by
  obtain ⟨a,ap,ac,ha⟩ := near (show 0 ≤ (n : ℝ) / X by linarith)
  refine ⟨a,ap,ac,by linarith [(abs_le.mp ha).2],ha,?_⟩
  rw [div_right_comm]
  exact relative h ha

#print axioms near
#print axioms relative
#print axioms scale
end GramRound
