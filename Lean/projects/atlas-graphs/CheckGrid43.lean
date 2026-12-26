import Grid43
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
def flood43 (es : Array (Name × Name)) (x : Name) : NameSet := Id.run do
  let mut s : NameSet := ({} : NameSet).insert x
  for _ in [:es.size+1] do
    let mut changed := false
    for (a,b) in es do
      if s.contains a && !s.contains b then
        s := s.insert b
        changed := true
    if !changed then break
  return s

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut ns := #[]
  let mut es := #[]
  for (n,c) in env.constants do
    if keep42 n then
      ns := ns.push n
      for d in c.getUsedConstantsAsSet do
        if keep42 d && d != n && (env.find? d).isSome then es := es.push (d,n)
  unless ns.size == 303 && es.size == 1045 do throwError "scope changed {ns.size} {es.size}"
  let rev := es.map Prod.swap
  let check := fun (a b : Name) (xs : List Name) => do
    let up := flood43 es a
    let down := flood43 rev b
    let inside := ns.filter fun n => up.contains n && down.contains n
    unless inside.size == xs.length && xs.all inside.contains do throwError "interval mismatch {inside}"
  let grid := [`LayerBalance.layerOf,`LayerBalance.layerSet,`LayerBalance.Tlayer,`PolyParity.Ppoly,
    `LayerBalance.layerOf_le_self,`LayerBalance.sum_liveSet_eq_sum_layers,`LayerBalance.Vchi_eq_sum_layers,`PolyParity.Ppoly_one]
  check grid.head! grid.getLast! grid
  for a in grid do
    for b in grid do
      unless es.contains (a,b) == Grid43.refs.contains (grid.idxOf a, grid.idxOf b) do
        throwError "edge mismatch {a} {b}"
  let x := `PrimePairSwap.QuadChar
  let y := `PrimePairSwap.firstHit_swap_props
  for z in [`PrimePairSwap.isLive,`PrimePairSwap.prime_swap_chi,`PrimePairSwap.term] do
    check x z [x,z]
    check z y [z,y]
    unless es.contains (x,z) && es.contains (z,y) do throwError "missing cover"
  logInfo "PASS 303 declarations, 1045 references, exact 8-element interval, all 64 adjacency entries, six obstruction covers"
