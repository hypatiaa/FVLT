import Cross
import CrystalBridge
import PolyParity
import Price41
import Collapse41
import Character40
import LayerBalance
import PrimePairSwap
import Order39
open Lean
def keep42 (n : Name) : Bool :=
  n == `RiemannHypothesis || [`WindCap,`Ratioque.CrystalBridge,`Endpoint,`PolyParity,`LayerBalance,`Occupation,`PrimePairSwap,`PrimitiveAtlas].contains n.getPrefix
run_cmd do
  let env ← getEnv
  for (n,c) in env.constants do
    if keep42 n  then
      logInfo m!"N|{n.toString}|{if c.isTheorem then "theorem" else if c matches .defnInfo _ then "definition" else "other constant"}"
      for d in c.getUsedConstantsAsSet do
        if keep42 d && d != n && (env.find? d).isSome then
          logInfo m!"E|{d.toString}|{n.toString}|{if c.type.getUsedConstantsAsSet.contains d then "statement" else "body"}"
