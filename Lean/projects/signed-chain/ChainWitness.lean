import ChainGram
noncomputable section
namespace SignedCut.Scales.Sieve.Gram.Example
open RHConnections.ArithmeticFourierShortBlocks RHConnections.ArithmeticFourierInversion
open SignedCut.Scales.Dilation
open SignedCut.Scales.Neighbor (times pp)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem base (x h : ℕ) : inc (S 1) x h = mass (Finset.Ioc x (x+h)) := by
  unfold inc S
  rw [← Finset.sum_Ioc_consecutive (f := fun n => (g 1 * muR) n) (Nat.zero_le x) (Nat.le_add_right x h),add_sub_cancel_left]
  rfl
theorem composite (x h : ℕ) : lower (primesTo (2*x+2*h)) (target x h) =
    mass ((target x h) \ (survivors x h)) := by
  have hp : ∀ p ∈ primesTo (2*x+2*h), Nat.Prime p := by
    intro p hp
    simp only [primesTo, Finset.mem_toList, Finset.mem_filter] at hp
    exact hp.2.1
  have sub : survivors x h ⊆ target x h := fun _ hn => ((survives _ _ _).mp hn).1
  have hs : mass ((target x h) \ (survivors x h)) + mass (survivors x h) = mass (target x h) :=
    Finset.sum_sdiff sub
  exact add_right_cancel ((decomposition _ hp (target x h)).symm.trans hs.symm)
theorem c8 : coeff 1 8 = (-1:ℝ)/8 := by
  rw [show coeff 1 8 = _ from pp 2 2 (by norm_num)]
  norm_num
theorem c9 : coeff 1 9 = (-2:ℝ)/9 := by
  rw [show coeff 1 9 = _ from pp 3 1 (by norm_num)]
  norm_num
theorem c15 : coeff 1 15 = (8:ℝ)/15 := by
  rw [times 15 3 5 (by decide) (by decide),show coeff 1 3 = _ from pp 3 0 (by norm_num),show coeff 1 5 = _ from pp 5 0 (by norm_num)]
  norm_num
theorem c16 : coeff 1 16 = (-1:ℝ)/16 := by
  rw [show coeff 1 16 = _ from pp 2 3 (by norm_num)]
  norm_num
theorem c17 : coeff 1 17 = (-16:ℝ)/17 := by
  rw [show coeff 1 17 = _ from pp 17 0 (by norm_num)]
  norm_num
theorem c18 : coeff 1 18 = (2:ℝ)/18 := by
  rw [times 18 2 9 (by decide) (by decide),show coeff 1 2 = _ from pp 2 0 (by norm_num),show coeff 1 9 = _ from pp 3 1 (by norm_num)]
  norm_num
theorem c33 : coeff 1 33 = (20:ℝ)/33 := by
  rw [times 33 3 11 (by decide) (by decide),show coeff 1 3 = _ from pp 3 0 (by norm_num),show coeff 1 11 = _ from pp 11 0 (by norm_num)]
  norm_num
theorem c35 : coeff 1 35 = (24:ℝ)/35 := by
  rw [times 35 5 7 (by decide) (by decide),show coeff 1 5 = _ from pp 5 0 (by norm_num),show coeff 1 7 = _ from pp 7 0 (by norm_num)]
  norm_num
theorem c29 : coeff 1 29 = (-28:ℝ)/29 := by
  rw [show coeff 1 29 = _ from pp 29 0 (by norm_num)]
  norm_num
theorem c30 : coeff 1 30 = (-8:ℝ)/30 := by
  rw [times 30 2 15 (by decide) (by decide),show coeff 1 2 = _ from pp 2 0 (by norm_num),times 15 3 5 (by decide) (by decide),show coeff 1 3 = _ from pp 3 0 (by norm_num),show coeff 1 5 = _ from pp 5 0 (by norm_num)]
  norm_num
theorem c31 : coeff 1 31 = (-30:ℝ)/31 := by
  rw [show coeff 1 31 = _ from pp 31 0 (by norm_num)]
  norm_num
theorem c32 : coeff 1 32 = (-1:ℝ)/32 := by
  rw [show coeff 1 32 = _ from pp 2 4 (by norm_num)]
  norm_num
theorem c34 : coeff 1 34 = (16:ℝ)/34 := by
  rw [times 34 2 17 (by decide) (by decide),show coeff 1 2 = _ from pp 2 0 (by norm_num),show coeff 1 17 = _ from pp 17 0 (by norm_num)]
  norm_num
theorem c36 : coeff 1 36 = (2:ℝ)/36 := by
  rw [times 36 4 9 (by decide) (by decide),show coeff 1 4 = _ from pp 2 1 (by norm_num),show coeff 1 9 = _ from pp 3 1 (by norm_num)]
  norm_num
theorem c57 : coeff 1 57 = (36:ℝ)/57 := by
  rw [times 57 3 19 (by decide) (by decide),show coeff 1 3 = _ from pp 3 0 (by norm_num),show coeff 1 19 = _ from pp 19 0 (by norm_num)]
  norm_num
theorem c63 : coeff 1 63 = (12:ℝ)/63 := by
  rw [times 63 9 7 (by decide) (by decide),show coeff 1 9 = _ from pp 3 1 (by norm_num),show coeff 1 7 = _ from pp 7 0 (by norm_num)]
  norm_num
theorem c65 : coeff 1 65 = (48:ℝ)/65 := by
  rw [times 65 5 13 (by decide) (by decide),show coeff 1 5 = _ from pp 5 0 (by norm_num),show coeff 1 13 = _ from pp 13 0 (by norm_num)]
  norm_num
theorem c69 : coeff 1 69 = (44:ℝ)/69 := by
  rw [times 69 3 23 (by decide) (by decide),show coeff 1 3 = _ from pp 3 0 (by norm_num),show coeff 1 23 = _ from pp 23 0 (by norm_num)]
  norm_num
theorem sv0 : survivors 7 2 = {17} := by
  ext n
  simp only [survivors,survives,primesTo,Finset.mem_toList]
  rw [← Finset.mem_filter (p := fun n => ∀ p ∈ _, ¬ p ∣ n)]
  revert n
  rw [← Finset.ext_iff]
  decide
theorem k0 : K 7 2 0 = 1 := by
  change ((survivors 7 2).card : ℝ) = _
  rw [sv0]
  norm_num
theorem a0 : A 2 7 2 0 = -25/72 := by
  change inc (S 1) 7 2 = _
  rw [base,show Finset.Ioc 7 (7+2) = {8,9} by decide]
  norm_num [mass,c8,c9]
theorem l0 : L 7 2 0 = 8/15 := by
  change lower (primesTo (2*7+2*2)) (target 7 2) = _
  rw [composite,show target 7 2 \ survivors 7 2 = {15} by rw [sv0]; decide]
  norm_num [mass,c15]
theorem sv1 : survivors 14 4 = {29,31} := by
  ext n
  simp only [survivors,survives,primesTo,Finset.mem_toList]
  rw [← Finset.mem_filter (p := fun n => ∀ p ∈ _, ¬ p ∣ n)]
  revert n
  rw [← Finset.ext_iff]
  decide
theorem k1 : K 7 2 1 = 2 := by
  change ((survivors 14 4).card : ℝ) = _
  rw [sv1]
  norm_num
theorem a1 : A 2 7 2 1 = -4397/12240 := by
  change inc (S 1) 14 4 = _
  rw [base,show Finset.Ioc 14 (14+4) = {15,16,17,18} by decide]
  norm_num [mass,c15,c16,c17,c18]
theorem l1 : L 7 2 1 = 1492/1155 := by
  change lower (primesTo (2*14+2*4)) (target 14 4) = _
  rw [composite,show target 14 4 \ survivors 14 4 = {33,35} by rw [sv1]; decide]
  norm_num [mass,c33,c35]
theorem sv2 : survivors 28 8 = {59,61,67,71} := by
  ext n
  simp only [survivors,survives,primesTo,Finset.mem_toList]
  rw [← Finset.mem_filter (p := fun n => ∀ p ∈ _, ¬ p ∣ n)]
  revert n
  rw [← Finset.ext_iff]
  decide
theorem k2 : K 7 2 2 = 4 := by
  change ((survivors 28 8).card : ℝ) = _
  rw [sv2]
  norm_num
theorem a2 : A 2 7 2 2 = -700296923/1694579040 := by
  change inc (S 1) 28 8 = _
  rw [base,show Finset.Ioc 28 (28+8) = {29,30,31,32,33,34,35,36} by decide]
  norm_num [mass,c29,c30,c31,c32,c33,c34,c35,c36]
theorem l2 : L 7 2 2 = 1311236/596505 := by
  change lower (primesTo (2*28+2*8)) (target 28 8) = _
  rw [composite,show target 28 8 \ survivors 28 8 = {57,63,65,69} by rw [sv2]; decide]
  norm_num [mass,c57,c63,c65,c69]
theorem witness :
    let a := A 2 7 2
    let l := L 7 2
    let k := K 7 2
    0 < dot 3 l k ∧ 997^2 * dot 3 l l * dot 3 k k < 1000^2 * (dot 3 l k)^2 ∧
    2 * dot 3 a a < dot 3 a (model 7 2) := by
  have e (t : ℕ) : model 7 2 t = L 7 2 t - K 7 2 t := rfl
  norm_num [dot,Finset.sum_range_succ,e,a0,l0,k0,a1,l1,k1,a2,l2,k2]
end SignedCut.Scales.Sieve.Gram.Example
