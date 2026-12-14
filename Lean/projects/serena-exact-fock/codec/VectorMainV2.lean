import DeclVector
import DeclVectorV2
import KernelPayload
import Lean.Util.CollectAxioms

open Lean ExactVectors

namespace LeanVectorV2CLI

def loadModule (mod : String) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{ module := mod.toName }] {}

def recheck (env : Environment) (params : List Name) (type value : Expr) :=
  let rec fresh (i : Nat) : Nat → Name
    | 0 => .num `ExactVectors.ReplayV2 i
    | fuel + 1 =>
      let name := Name.num `ExactVectors.ReplayV2 i
      if env.contains name then fresh (i + 1) fuel else name
  let name := fresh 0 1024
  env.addDeclCore 10000000 4096 (.thmDecl ⟨⟨name, params, type⟩, value, [name]⟩) none

def demo : IO Unit := do
  let env ← loadModule "Init"
  let nat := mkConst `Nat
  let numeral := fun (n : Nat) => Expr.lit (.natVal n)
  let prop := mkApp3 (mkConst `Eq [.succ .zero]) nat (numeral 2) (numeral 2)
  let proof := fun n => mkApp2 (mkConst `Eq.refl [.succ .zero]) nat (numeral n)
  let x1 := ExprVector.encode (proof 2)
  let x2 := ExprVectorV2.encode (proof 2)
  let y2 := ExprVectorV2.encode (proof 3)
  let type ← IO.ofExcept <| ExprVectorV2.decode (ExprVectorV2.encode prop)
  let good ← IO.ofExcept <| ExprVectorV2.decode x2
  let bad ← IO.ofExcept <| ExprVectorV2.decode y2
  unless good.equal (proof 2) && bad.equal (proof 3) do
    throw (IO.userError "v2 structural round-trip mismatch")
  unless (recheck env [] type good).isOk do
    throw (IO.userError "expected 2 = 2 to pass")
  match recheck env [] type bad with
  | .error (.declTypeMismatch ..) => pure ()
  | _ => throw (IO.userError "expected declaration type mismatch for 3 = 3")
  IO.println (Json.mkObj [
    ("v1Coordinates", toJson x1.size),
    ("v2Coordinates", toJson x2.size),
    ("v2Nodes", toJson ((ExprVectorV2.nodeCountOf x2).getD 0)),
    ("goal", toJson "2 = 2"),
    ("original", toJson "accepted"),
    ("mutated", toJson "rejected: declaration type mismatch")]).compress

def kernelDeclCheck : IO Unit := do
  let env ← loadModule "Init"
  let defName := `ExactVectors.V2.KernelCheckedDef
  let defDecl : Declaration := .defnDecl {
    name := defName
    levelParams := []
    type := .const ``Nat []
    value := .lit (.natVal 42)
    hints := .regular 1
    safety := .safe
  }
  let defVec := KernelPayload.encode defDecl
  let decodedDef ← IO.ofExcept (KernelPayload.decode defVec)
  let .ok env1 := env.addDeclCore 1000000 1000 decodedDef none
    | throw (IO.userError "Kernel rejected KernelPayload.Declaration defnDecl")
  let indName := `ExactVectors.V2.KernelCheckedInductive
  let ctorName := Name.str indName "mk"
  let indDecl : Declaration := .inductDecl [] 0 [
    ⟨indName, .sort (.succ .zero), [⟨ctorName, .const indName []⟩]⟩] false
  let indVec := KernelPayload.encode indDecl
  let decodedInd ← IO.ofExcept (KernelPayload.decode indVec)
  let .ok env2 := env1.addDeclCore 1000000 1000 decodedInd none
    | throw (IO.userError "Kernel rejected KernelPayload.Declaration inductDecl")
  unless (env2.find? defName).isSome && (env2.find? ctorName).isSome do
    throw (IO.userError "Kernel did not register KernelPayload.Declaration fixtures")
  IO.println (Json.mkObj [
    ("defnCoords", toJson defVec.size),
    ("inductCoords", toJson indVec.size),
    ("kernelReplay", toJson "accepted")]).compress

def printPacketV2 (info : ConstantInfo) : IO Unit :=
  IO.println (DeclVectorV2.encode info).toPacketJSON.compress

def benchModule (mod : String) : IO Unit := do
  let env ← loadModule mod
  let some modIdx := env.getModuleIdx? mod.toName | throw (IO.userError s!"unknown module {mod}")
  let mut decls : Array (Name × ConstantInfo) := #[]
  for (name, info) in env.constants do
    if env.getModuleIdxFor? name == some modIdx then
      decls := decls.push (name, info)
  decls := decls.qsort (fun a b => a.1.toString < b.1.toString)
  let mut mismatches := 0
  let mut v1Total := 0
  let mut v2Total := 0
  let mut v2NodesTotal := 0
  let mut savings : Array (Nat × Nat × Nat × String) := #[]
  for (name, info) in decls do
    let v1T := ExprVector.encode info.type
    let v2T := ExprVectorV2.encode info.type
    v1Total := v1Total + v1T.size
    v2Total := v2Total + v2T.size
    v2NodesTotal := v2NodesTotal + ((ExprVectorV2.nodeCountOf v2T).getD 0)
    match ExprVectorV2.decode v2T with
    | .ok decT =>
      unless decT.equal info.type do
        mismatches := mismatches + 1
    | .error _ =>
      mismatches := mismatches + 1
    let mut declV1 := v1T.size
    let mut declV2 := v2T.size
    if let some val := info.value? (allowOpaque := true) then
      let v1V := ExprVector.encode val
      let v2V := ExprVectorV2.encode val
      v1Total := v1Total + v1V.size
      v2Total := v2Total + v2V.size
      v2NodesTotal := v2NodesTotal + ((ExprVectorV2.nodeCountOf v2V).getD 0)
      declV1 := declV1 + v1V.size
      declV2 := declV2 + v2V.size
      match ExprVectorV2.decode v2V with
      | .ok decV =>
        unless decV.equal val do
          mismatches := mismatches + 1
      | .error _ =>
        mismatches := mismatches + 1
    let saved := if declV1 >= declV2 then declV1 - declV2 else 0
    savings := savings.push (saved, declV1, declV2, name.toString)
  savings := savings.qsort (fun a b => a.1 > b.1)
  let topJson := (savings.extract 0 10).map fun (saved, d1, d2, nm) =>
    Json.mkObj [
      ("name", toJson nm),
      ("v1Coords", toJson d1),
      ("v2Coords", toJson d2),
      ("savedCoords", toJson saved)
    ]
  IO.println (Json.mkObj [
    ("module", toJson mod),
    ("declarations", toJson decls.size),
    ("mismatches", toJson mismatches),
    ("v1TotalCoords", toJson v1Total),
    ("v2TotalCoords", toJson v2Total),
    ("v2TotalNodes", toJson v2NodesTotal),
    ("top10Savings", Json.arr topJson)
  ]).compress

private def checkDecodedAgainstEnv (env : Environment) (d : DecodedDecl) : IO Bool := do
  let some orig := env.find? d.name | throw (IO.userError s!"unknown declaration {d.name}")
  unless d.universeParameters == orig.levelParams && d.type.equal orig.type do
    throw (IO.userError s!"decoded type or universe parameters differ for {d.name}")
  match d.value, orig.value? (allowOpaque := true) with
  | some dv, some ov =>
    unless dv.equal ov do
      throw (IO.userError s!"decoded value differs for {d.name}")
  | none, none => pure ()
  | _, _ => throw (IO.userError s!"decoded value presence mismatch for {d.name}")
  if d.kind == .theoremValue then
    if let some value := d.value then
      unless (recheck env d.universeParameters d.type value).isOk do
        throw (IO.userError s!"kernel rejected reconstructed proof of {d.name}")
      return true
  return false

def verifyFile (env : Environment) (file : String) (auditModule : Option String := none) : IO Unit := do
  let handle ← IO.FS.Handle.mk file .read
  let mut records := 0
  let mut proofs := 0
  let mut reports : Array Json := #[]
  repeat
    let line ← handle.getLine
    if line.isEmpty then break
    if line.trimAscii.toString.isEmpty then continue
    let json ← IO.ofExcept (Json.parse line)
    let fmt ← IO.ofExcept ((← IO.ofExcept (json.getObjVal? "format")).getStr?)
    let decoded ← match fmt with
      | "lean-decl-vector/1" =>
        let pkt ← IO.ofExcept (DeclVector.ofPacketJSON json)
        let actual ← IO.ofExcept (DeclVector.fromEnvironment env pkt.name)
        unless actual.toPacketJSON == pkt.toPacketJSON do
          throw (IO.userError s!"v1 packet differs from imported declaration {pkt.name}")
        IO.ofExcept pkt.decode
      | "lean-decl-vector/2" =>
        let pkt ← IO.ofExcept (DeclVectorV2.ofPacketJSON json)
        let actual ← IO.ofExcept (DeclVectorV2.fromEnvironment env pkt.name)
        unless actual.toPacketJSON == pkt.toPacketJSON do
          throw (IO.userError s!"v2 packet differs from imported declaration {pkt.name}")
        IO.ofExcept pkt.decode
      | other => throw (IO.userError s!"unsupported packet format {other}")
    let rechecked ← checkDecodedAgainstEnv env decoded
    if rechecked then
      proofs := proofs + 1
    if auditModule.isSome then
      let axioms ← (collectAxioms decoded.name : CoreM (Array Name)).toIO'
        { fileName := file, fileMap := default } { env := env }
      reports := reports.push (Json.mkObj [
        ("packet", json),
        ("kernelRechecked", toJson rechecked),
        ("transitiveAxioms", toJson (axioms.map Name.toString))])
    records := records + 1
  if records == 0 then throw (IO.userError "empty packet file")
  let counts := [("matched", toJson records), ("recheckedTheorems", toJson proofs)]
  let fields := match auditModule with
    | none => counts
    | some mod => counts ++ [("format", toJson "lean-vector-kernel-audit/1"),
        ("module", toJson mod), ("leanVersion", toJson Lean.versionString),
        ("declarations", Json.arr reports)]
  IO.println (Json.mkObj fields).compress

def run (args : List String) : IO Unit := do
  match args with
  | ["demo"] => demo
  | ["kernel-decl-check"] => kernelDeclCheck
  | ["bench-module", mod] => benchModule mod
  | [command, mod, key] =>
    let env ← loadModule mod
    if command == "verify" then
      return ← verifyFile env key
    if command == "verify-audit" then
      return ← verifyFile env key (some mod)
    let name ← if command.endsWith "-json" then
        IO.ofExcept (Json.parse key >>= nameOfPacketJson)
      else pure key.toName
    let some info := env.find? name | throw (IO.userError s!"unknown declaration {name}")
    match command with
    | "export" | "export-json" => printPacketV2 info
    | "export-closure" | "export-closure-json" =>
      for dep in collectHelperClosure env name do
        if let some depInfo := env.find? dep then
          printPacketV2 depInfo
    | "edges" | "edges-json" =>
      let edges ← IO.ofExcept (DeclVectorV2.encode info).references
      IO.println (Json.arr (edges.map ReferenceEdge.toJson)).compress
    | _ => throw (IO.userError s!"unknown command {command}")
  | _ =>
    throw (IO.userError "usage: leanVectorV2 demo | kernel-decl-check | bench-module MODULE | export/export-closure/edges[-json] MODULE DECL | verify/verify-audit MODULE FILE.jsonl")

end LeanVectorV2CLI

def main (args : List String) : IO UInt32 := do
  try
    LeanVectorV2CLI.run args
    return 0
  catch e =>
    IO.eprintln e
    return 1
