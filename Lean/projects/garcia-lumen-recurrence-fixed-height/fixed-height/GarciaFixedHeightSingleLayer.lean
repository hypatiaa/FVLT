import GarciaFixedHeightAssembly

namespace AtlasPairs.SupercharUnconditional.FixedHeight
open scoped ArithmeticFunction.Moebius

private theorem prime_64453 : Nat.Prime 64453 := by norm_num

/-- One nonzero layer in the actual height-64,463 certificate. -/
theorem layer_64463_64453 : layer scale 64463 64453 = ⟨-7757351,-7757350⟩ := by
  have hc : Nat.Coprime 64453 6 := by decide
  have hm : μ 64453 = -1 := ArithmeticFunction.moebius_apply_prime prime_64453
  have hfac : (64453 : ℕ).primeFactors = {64453} := prime_64453.primeFactors
  norm_num [layer, hc, hm, sumI, prefixTable, window, scale, weightIV, weightNum, weightDen,
    rat, ceilDiv, zero, add, sub, square, mulRat, hfac]

theorem layer_64463_64453_sound :
    Holds scale ⟨-7757351,-7757350⟩ (layerReal 64463 64453) := by
  rw [← layer_64463_64453]
  apply layer_sound (S := scale) (by norm_num [scale]) (replaySound scale)
  simp

example : layer scale 64463 64453 ≠ ⟨-7757350,-7757350⟩ := by
  rw [layer_64463_64453]
  decide

#print axioms layer_64463_64453_sound

end AtlasPairs.SupercharUnconditional.FixedHeight
