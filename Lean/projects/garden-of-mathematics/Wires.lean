import Mathlib
namespace GardenWire
open Real Matrix
noncomputable section
-- The rank of the crossing tensor and the same-side (vector) flattening.
def single : Matrix (Fin 1) (Fin 4) ℚ := !![1,0,0,1]
def inverse : Matrix (Fin 4) (Fin 1) ℚ := !![1;0;0;0]
theorem right_rank {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℚ) (B : Matrix n m ℚ) (e : A * B = 1) :
    A.rank = Fintype.card m := by
  have lo := Matrix.rank_mul_le_left A B
  rw [e, Matrix.rank_one] at lo
  have hi := Matrix.rank_le_card_width A.transpose
  rw [Matrix.rank_transpose] at hi
  exact le_antisymm hi lo

theorem inv_single : single * inverse = 1 := by
  ext i j
  fin_cases i; fin_cases j
  norm_num [single,inverse,Matrix.mul_apply,Fin.sum_univ_four]
theorem same_side : single.rank = 1 := by
  simpa using right_rank _ _ inv_single
theorem crossing : (1 : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by simp
theorem together :
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 single).rank = 3 := by
  have e : (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 single) *
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 inverse) = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [inv_single]
  simpa using right_rank _ _ e

-- A two-cut equality criterion valid beyond binary wires.
theorem score_gap (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (√((a+c)*(b+d)))^2 - (√(a*b)+√(c*d))^2 =
      (√(a*d)-√(c*b))^2 := by
  rw [Real.sq_sqrt (by positivity),Real.sqrt_mul ha,Real.sqrt_mul hc,
      Real.sqrt_mul ha,Real.sqrt_mul hc]
  linear_combination -(b+d)*(Real.sq_sqrt ha) - (a+c)*(Real.sq_sqrt hb) -
    (b+d)*(Real.sq_sqrt hc) - (a+c)*(Real.sq_sqrt hd) -
    ((√a)^2+(√c)^2-a-c)*(Real.sq_sqrt hb) - ((√a)^2+(√c)^2-a-c)*(Real.sq_sqrt hd)

theorem direct_cheaper (bits : ℝ) (h : 0 < bits) :
    √2 * bits < 2 * bits := by
  apply mul_lt_mul_of_pos_right _ h
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
end
end GardenWire
