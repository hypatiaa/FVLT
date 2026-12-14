import DeclVector
import ExprVectorV2

open Lean

namespace ExactVectors

structure DeclVectorV2 where
  name : Name
  universeParameters : List Name
  kind : DeclKind
  type : Array Int
  value : Option (Array Int)
  deriving BEq, Repr

namespace DeclVectorV2

private def kindOf : ConstantInfo → DeclKind
  | .axiomInfo _ => .axiom
  | .defnInfo _ => .definition
  | .thmInfo _ => .theoremValue
  | .opaqueInfo _ => .opaqueValue
  | .quotInfo _ => .quotient
  | .inductInfo _ => .inductiveType
  | .ctorInfo _ => .constructor
  | .recInfo _ => .recursor

def encode (info : ConstantInfo) : DeclVectorV2 where
  name := info.name
  universeParameters := info.levelParams
  kind := kindOf info
  type := ExprVectorV2.encode info.type
  value := (info.value? (allowOpaque := true)).map ExprVectorV2.encode

def fromEnvironment (env : Environment) (name : Name) : Except String DeclVectorV2 :=
  match env.find? name with
  | some info => .ok (encode info)
  | none => .error s!"Unknown Lean declaration: {name}"

def decode (packet : DeclVectorV2) : Except String DecodedDecl := do
  let type ← ExprVectorV2.decode packet.type
  let value ← packet.value.mapM ExprVectorV2.decode
  return ⟨packet.name, packet.universeParameters, packet.kind, type, value⟩

def toPacketJSON (packet : DeclVectorV2) : Json :=
  Json.mkObj [
    ("format", .str "lean-decl-vector/2"),
    ("name", nameToPacketJson packet.name),
    ("universeParameters", .arr (packet.universeParameters.toArray.map nameToPacketJson)),
    ("kind", .str packet.kind.tag),
    ("type", vectorToPacketJson packet.type),
    ("value", (packet.value.map vectorToPacketJson).getD .null)
  ]

def ofPacketJSON (json : Json) : Except String DeclVectorV2 := do
  let version ← (← json.getObjVal? "format").getStr?
  unless version == "lean-decl-vector/2" do
    throw s!"Unsupported declaration vector v2 format: {version}"
  let name ← nameOfPacketJson (← json.getObjVal? "name")
  let parameters ← (← (← json.getObjVal? "universeParameters").getArr?).mapM nameOfPacketJson
  let kind ← DeclKind.ofTag (← (← json.getObjVal? "kind").getStr?)
  let type ← vectorOfPacketJson (← json.getObjVal? "type")
  let value ← match ← json.getObjVal? "value" with
    | .null => pure none
    | value => some <$> vectorOfPacketJson value
  let packet := DeclVectorV2.mk name parameters.toList kind type value
  let _ ← packet.decode
  return packet

def references (packet : DeclVectorV2) : Except String (Array ReferenceEdge) :=
  DecodedDecl.references <$> packet.decode

end DeclVectorV2

private def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def isAuxiliaryHelperFor (root target : Name) : Bool :=
  if target == root then
    false
  else
    let rs := root.toString
    let ts := target.toString
    ts.startsWith (rs ++ ".") ||
      (containsSubstr ts "_private." && containsSubstr ts ("." ++ rs ++ ".")) ||
      containsSubstr ts "._f" ||
      containsSubstr ts "._proof_" ||
      containsSubstr ts ".match_" ||
      containsSubstr ts "._unary" ||
      containsSubstr ts "._cstage"

private def sharesModuleStem (root target : Name) : Bool :=
  let rs := root.toString
  let ts := target.toString
  ts.startsWith (rs ++ ".") ||
    (containsSubstr ts ("." ++ rs ++ ".") &&
      (containsSubstr ts "._proof_" || containsSubstr ts ".match_" ||
       containsSubstr ts "._f" || containsSubstr ts "._unary" || containsSubstr ts "._cstage"))

/-- Collect `root` plus referenced internal compiler/proof helper declarations up to `maxDepth`. -/
def collectHelperClosure (env : Environment) (root : Name) (maxDepth : Nat := 4) : Array Name :=
  let rec bfs (depth : Nat) (frontier : List Name) (seen : Std.HashSet Name) (order : Array Name) :
      Array Name :=
    match depth with
    | 0 => order
    | d + 1 =>
      if frontier.isEmpty then
        order
      else
        Id.run do
          let mut nextFrontier : List Name := []
          let mut seen' := seen
          let mut order' := order
          for cur in frontier do
            if let some info := env.find? cur then
              let edges := DecodedDecl.references ⟨info.name, info.levelParams, .theoremValue, info.type, info.value? (allowOpaque := true)⟩
              for edge in edges do
                let tgt := edge.target
                if !seen'.contains tgt && env.contains tgt &&
                    (sharesModuleStem root tgt || (cur != root && isAuxiliaryHelperFor root tgt)) then
                  seen' := seen'.insert tgt
                  order' := order'.push tgt
                  nextFrontier := nextFrontier ++ [tgt]
          bfs d nextFrontier seen' order'
  if !env.contains root then
    #[]
  else
    let initSeen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
    bfs maxDepth [root] initSeen #[root]

end ExactVectors
