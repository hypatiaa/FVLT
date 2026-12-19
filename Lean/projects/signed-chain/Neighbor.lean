import ScaleTail
noncomputable section
namespace SignedCut.Scales.Neighbor
open RHConnections.ArithmeticFourierInversion RHConnections.ArithmeticFourierShortBlocks
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem atom (x : ℕ) : inc (S 1) x 1 = coeff 1 (x+1) := by
  unfold inc S
  rw [show Finset.Ioc 0 (x+1) = insert (x+1) (Finset.Ioc 0 x) by ext; simp; omega,
    Finset.sum_insert (by simp),add_sub_cancel_right]
  rfl

theorem combine (x h k : ℕ) :
    inc (S 1) x (h+k) = inc (S 1) x h + inc (S 1) (x+h) k := by
  unfold inc
  rw [Nat.add_assoc]
  ring

theorem pp (p k : ℕ) (hp : p.Prime) :
    coeff 1 (p^(k+1)) = ((1:ℝ)-p)/(p:ℝ)^(k+1) := by
  rw [scalar_coeff_prime_pow 1 p k hp]
  simp [g_apply]
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  simp only [pow_succ]
  field_simp

theorem times (n a b : ℕ) (h : n = a*b) (co : a.Coprime b) :
    coeff 1 n = coeff 1 a * coeff 1 b := by
  rw [h, (scalar_coeff_multiplicative 1).map_mul_of_coprime co]

private theorem prime884129 : Nat.Prime 884129 := by norm_num
private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime2267 : Nat.Prime 2267 := by norm_num
private theorem prime884131 : Nat.Prime 884131 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime3299 : Nat.Prime 3299 := by norm_num
private theorem prime193 : Nat.Prime 193 := by norm_num
private theorem prime509 : Nat.Prime 509 := by norm_num
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime7247 : Nat.Prime 7247 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime25261 : Nat.Prime 25261 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime197 : Nat.Prime 197 := by norm_num

def reinforces (x h : ℕ) (m d : ℝ) : Prop :=
  let A := inc (S 1) x h
  let B := inc (S 1) (x+h) h
  m*(A^2+B^2) < d*(2*A*B)

theorem at1 : inc (S 1) 884128 1 = (-884128:ℝ)/884129 := by
  rw [atom]
  rw [show coeff 1 884129 = _ from pp 884129 0 prime884129]
  norm_num

theorem at2 : inc (S 1) 884129 1 = (-217536:ℝ)/884130 := by
  rw [atom]
  rw [times 884130 2 442065 (by decide) (by decide)]
  rw [show coeff 1 2 = _ from pp 2 0 prime2]
  rw [times 442065 3 147355 (by decide) (by decide)]
  rw [show coeff 1 3 = _ from pp 3 0 prime3]
  rw [times 147355 5 29471 (by decide) (by decide)]
  rw [show coeff 1 5 = _ from pp 5 0 prime5]
  rw [times 29471 13 2267 (by decide) (by decide)]
  rw [show coeff 1 13 = _ from pp 13 0 prime13]
  rw [show coeff 1 2267 = _ from pp 2267 0 prime2267]
  norm_num

theorem at3 : inc (S 1) 884130 1 = (-884130:ℝ)/884131 := by
  rw [atom]
  rw [show coeff 1 884131 = _ from pp 884131 0 prime884131]
  norm_num

theorem at4 : inc (S 1) 884131 1 = (-217668:ℝ)/884132 := by
  rw [atom]
  rw [times 884132 4 221033 (by decide) (by decide)]
  rw [show coeff 1 4 = _ from pp 2 1 prime2]
  rw [times 221033 67 3299 (by decide) (by decide)]
  rw [show coeff 1 67 = _ from pp 67 0 prime67]
  rw [show coeff 1 3299 = _ from pp 3299 0 prime3299]
  norm_num

theorem at5 : inc (S 1) 884132 1 = (-195072:ℝ)/884133 := by
  rw [atom]
  rw [times 884133 9 98237 (by decide) (by decide)]
  rw [show coeff 1 9 = _ from pp 3 1 prime3]
  rw [times 98237 193 509 (by decide) (by decide)]
  rw [show coeff 1 193 = _ from pp 193 0 prime193]
  rw [show coeff 1 509 = _ from pp 509 0 prime509]
  norm_num

theorem at6 : inc (S 1) 884133 1 = (-434760:ℝ)/884134 := by
  rw [atom]
  rw [times 884134 2 442067 (by decide) (by decide)]
  rw [show coeff 1 2 = _ from pp 2 0 prime2]
  rw [times 442067 61 7247 (by decide) (by decide)]
  rw [show coeff 1 61 = _ from pp 61 0 prime61]
  rw [show coeff 1 7247 = _ from pp 7247 0 prime7247]
  norm_num

theorem at7 : inc (S 1) 884134 1 = (-606240:ℝ)/884135 := by
  rw [atom]
  rw [times 884135 5 176827 (by decide) (by decide)]
  rw [show coeff 1 5 = _ from pp 5 0 prime5]
  rw [times 176827 7 25261 (by decide) (by decide)]
  rw [show coeff 1 7 = _ from pp 7 0 prime7]
  rw [show coeff 1 25261 = _ from pp 25261 0 prime25261]
  norm_num

theorem at8 : inc (S 1) 884135 1 = (-62720:ℝ)/884136 := by
  rw [atom]
  rw [times 884136 8 110517 (by decide) (by decide)]
  rw [show coeff 1 8 = _ from pp 2 2 prime2]
  rw [times 110517 3 36839 (by decide) (by decide)]
  rw [show coeff 1 3 = _ from pp 3 0 prime3]
  rw [times 36839 11 3349 (by decide) (by decide)]
  rw [show coeff 1 11 = _ from pp 11 0 prime11]
  rw [times 3349 17 197 (by decide) (by decide)]
  rw [show coeff 1 17 = _ from pp 17 0 prime17]
  rw [show coeff 1 197 = _ from pp 197 0 prime197]
  norm_num

theorem block2_0 : inc (S 1) 884128 2 = (-884128:ℝ)/884129 + (-217536:ℝ)/884130 := by
  rw [combine 884128 1 1,at1,show 884128+1 = 884129 by decide,at2]

theorem block2_2 : inc (S 1) 884130 2 = (-884130:ℝ)/884131 + (-217668:ℝ)/884132 := by
  rw [combine 884130 1 1,at3,show 884130+1 = 884131 by decide,at4]

theorem block2_4 : inc (S 1) 884132 2 = (-195072:ℝ)/884133 + (-434760:ℝ)/884134 := by
  rw [combine 884132 1 1,at5,show 884132+1 = 884133 by decide,at6]

theorem block2_6 : inc (S 1) 884134 2 = (-606240:ℝ)/884135 + (-62720:ℝ)/884136 := by
  rw [combine 884134 1 1,at7,show 884134+1 = 884135 by decide,at8]

theorem block4_0 : inc (S 1) 884128 4 = (-884128:ℝ)/884129 + (-217536:ℝ)/884130 + (-884130:ℝ)/884131 + (-217668:ℝ)/884132 := by
  rw [combine 884128 2 2,block2_0,show 884128+2 = 884130 by decide,block2_2]
  ring

theorem block4_4 : inc (S 1) 884132 4 = (-195072:ℝ)/884133 + (-434760:ℝ)/884134 + (-606240:ℝ)/884135 + (-62720:ℝ)/884136 := by
  rw [combine 884132 2 2,block2_4,show 884132+2 = 884134 by decide,block2_6]
  ring

theorem witness :
    reinforces 884128 1 1 5 ∧
    reinforces 884130 1 1 5 ∧
    reinforces 884132 1 1 5 ∧
    reinforces 884134 1 1 5 ∧
    reinforces 884128 2 99999999 100000000 ∧
    reinforces 884132 2 1 5 ∧
    reinforces 884128 4 1 5 := by
  unfold reinforces
  norm_num [at1,at2,at3,at4,at5,at6,at7,at8,block2_0,block2_2,block2_4,block2_6,block4_0,block4_4]

end SignedCut.Scales.Neighbor
