module

public import Sample8ShortSumFinalize
public meta import Sample8ShortSumFinalize

open Lean Elab Term Meta BSN Enclosure

elab "sample8NegativeCenterCheck%" : term => do
  let x ← negNear (← mkConstNear 399442115020845413673 1000000000000000000)
  let q ← elabTerm (← `((-399442115020845413673 / 1000000000000000000 : ℝ))) none
  let eps ← elabTerm (← `((1 / 20000000000000 : ℝ))) none
  mkVerifyLe `sample8NegativeCenterCheck x.x q eps x.proof x.neg x.cn x.cd x.rn x.rd

example :
    |-sfrac false 399442115020845413673 1000000000000000000 -
      (-399442115020845413673 / 1000000000000000000)| ≤ (1 / 20000000000000 : ℝ) :=
  sample8NegativeCenterCheck%
