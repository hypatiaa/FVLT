module

public import PanelMomentBlocks
public meta import PanelMomentPhase
public meta import PanelMomentBlocks

/-! Produce opaque, mergeable shared moment certificates with a single packed payload per block. -/

@[expose] public section

open Lean Elab Term Meta BSN

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

private structure ProofRange where
  lo : ℕ
  hi : ℕ
  data : Expr
  values : Array ℕ
  proof : Expr

private meta def makeRow (radix n : ℕ) : MetaM ProofRange := do
  let (nums, phaseRow, valid) ← buildPhaseRow n
  let logArg := radix * nums[0]!
  let mut g := 0
  for _ in [0:46] do
    g := 1 + logArg * g
  let values := #[g, nums[1]! * g, nums[2]! * g, nums[3]! * g, nums[4]! * g]
  let data := mkApp (mkConst ``Packed.row) phaseRow
  let proof := mkAppN (mkConst ``Packed.cert_row)
    #[natLitShared n, phaseRow, valid, BSN.reflBoolTrue, BSN.reflBoolTrue]
  return ⟨n, n+1, data, values, proof⟩

private meta def joinRanges (left right : ProofRange) : MetaM ProofRange := do
  unless left.hi == right.lo do throwError "moment blocks are not adjacent"
  let data := mkApp2 (mkConst ``Packed.add) left.data right.data
  let values := (left.values.zip right.values).map fun (a, b) => a + b
  let proof := mkAppN (mkConst ``Packed.cert_add)
    #[natLitShared left.lo, natLitShared left.hi, natLitShared right.hi,
      left.data, right.data, BSN.reflBoolTrue, BSN.reflBoolTrue, left.proof, right.proof]
  return ⟨left.lo, right.hi, data, values, proof⟩

private meta partial def makeBlock (radix lo hi : ℕ) : MetaM ProofRange := do
  if hi == lo+1 then return ← makeRow radix lo
  let mid := (lo+hi)/2
  joinRanges (← makeBlock radix lo mid) (← makeBlock radix mid hi)

/-- Export literal payloads so later joins need only the opaque theorem interfaces. -/
private meta def storeRange (block : ProofRange) : Expr :=
  let result := mkAppN (mkConst ``Packed.ofFive) (block.values.map natLitShared)
  let equalDigits := block.values.map (fun n =>
    mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (natLitShared n))
  let equality := mkAppN (mkConst ``Packed.eq_five) (#[block.data, result] ++ equalDigits)
  mkAppN (mkConst ``Packed.cert_cast)
    #[natLitShared block.lo, natLitShared block.hi, block.data, result, equality, block.proof]

private meta def readRange (proof : Expr) : MetaM ProofRange := do
  let tp ← inferType proof
  let_expr Packed.Cert lo hi payload := tp | throwError "expected a named packed moment certificate, got {tp}"
  unless payload.isAppOfArity ``Packed.ofFive 5 do
    throwError "expected a literal five-lane payload"
  let values ← payload.getAppArgs.mapM BSN.evalNat
  return ⟨← BSN.evalNat lo, ← BSN.evalNat hi, payload, values, proof⟩

elab "panelMomentBlock% " lo:num hi:num : term => do
  let a := lo.getNat
  let b := hi.getNat
  unless 1 ≤ a && a < b && b ≤ 691009 do throwError "invalid panel moment block"
  return storeRange (← makeBlock (← BSN.evalNat (mkConst ``radix)) a b)

elab "panelMomentJoin% " lhs:ident rhs:ident : term => do
  let l ← readRange (← elabTerm lhs none)
  let r ← readRange (← elabTerm rhs none)
  return storeRange (← joinRanges l r)

elab "panelMomentPayload% " name:ident : term =>
  return (← readRange (← elabTerm name none)).data

elab "panel_moment_theorem " name:ident " := " body:term : command =>
  Lean.Elab.Command.liftTermElabM do
    let value ← instantiateMVars (← elabTermAndSynthesize body none)
    let type ← instantiateMVars (← inferType value)
    let name := (← getCurrNamespace) ++ name.getId
    Lean.addDecl (.thmDecl { name, levelParams := [], type, value })

end FVLT.PhaseAwarePanels.FirstPanel.SharedShorts
