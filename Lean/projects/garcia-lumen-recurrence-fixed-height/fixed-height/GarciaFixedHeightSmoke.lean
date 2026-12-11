import GarciaFixedHeight

open AtlasPairs.SupercharUnconditional.FixedHeight

example : rat 10 (-1) 3 = ⟨-4,-3⟩ := by decide
example : square 10 ⟨-4,3⟩ = ⟨0,2⟩ := by decide
example : square 10 ⟨-5,-3⟩ = ⟨0,3⟩ := by decide
example : mulRat ⟨2,5⟩ (-1) 2 = ⟨-3,-1⟩ := by decide
example : sub ⟨2,5⟩ ⟨3,7⟩ = ⟨-5,2⟩ := by decide
theorem eval_one : eval scale 1 = ⟨500000000000,500000000000⟩ := by
  norm_num [eval, sumI, layer, prefixTable, window, scale, weightIV, weightNum, weightDen, rat,
    ceilDiv, zero, add, sub, square, mulRat, ArithmeticFunction.moebius_apply_one]

#print axioms eval_one
