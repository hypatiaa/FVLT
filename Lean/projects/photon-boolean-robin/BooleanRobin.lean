import Mathlib
import DualCounts

namespace FVLT.BooleanRobin

/-- The four signed vertices of a Boolean square. -/
def square (a b : ℚ) : ℚ := 1 - a - b + a*b

/-- Splitting a cube into signed square faces. -/
def cube (a b c : ℚ) : ℚ := square a b - c * square a b

theorem square_factors (a b : ℚ) : square a b = (1-a)*(1-b) := by
  unfold square
  ring

theorem cube_factors (a b c : ℚ) : cube a b c = (1-a)*(1-b)*(1-c) := by
  rw [cube, square_factors]
  ring

theorem cube_720_counts : 720 * cube (1/2) (1/3) (1/5) = 192 := by
  norm_num [cube, square]

theorem cube_1001_counts : 1001 * cube (1/7) (1/11) (1/13) = 720 := by
  norm_num [cube, square]

theorem joined_count :
    720720 * (cube (1/2) (1/3) (1/5) * cube (1/7) (1/11) (1/13)) = 138240 := by
  norm_num [cube, square]

theorem joined_count_eq_units :
    720720 * (cube (1/2) (1/3) (1/5) * cube (1/7) (1/11) (1/13)) =
      (Fintype.card (ZMod 720720)ˣ : ℚ) := by
  rw [joined_count, FVLT.DualCounts.dual_bin_count]
  rfl

/-- Divisor abundancy is inverse primitive density times the signed cube
product at the terminal prime-power weights. -/
theorem abundancy_from_two_cubes :
    (31*13*6*8*12*14 : ℚ) / 720720 =
      (720720 / 138240) * (cube (1/32) (1/27) (1/25) * cube (1/49) (1/121) (1/169)) := by
  norm_num [cube, square]

theorem robin_witness_rational :
    (31*13*6*8*12*14 : ℚ) / 720720 = 248/55 ∧ (248/55 : ℚ) < 296/64 := by
  norm_num

#print axioms joined_count
#print axioms joined_count_eq_units
#print axioms abundancy_from_two_cubes
#print axioms robin_witness_rational

end FVLT.BooleanRobin
