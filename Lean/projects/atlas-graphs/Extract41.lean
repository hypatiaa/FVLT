import PolyParity
import Price41
import Collapse41
import Character40
import LayerBalance
import PrimePairSwap
import Order39
open Lean
run_cmd do
  let env ← getEnv
  for (name,c) in env.constants do
    if c.isTheorem && [`Endpoint,`PolyParity,`LayerBalance,`Occupation,`PrimePairSwap,`PrimitiveAtlas].contains name.getPrefix then
      for dep in c.getUsedConstantsAsSet do
        if let some d := env.find? dep then
          if d.isTheorem && [`Endpoint,`PolyParity,`LayerBalance,`Occupation,`PrimePairSwap,`PrimitiveAtlas].contains dep.getPrefix then
            logInfo m!"{dep} -> {name}"




