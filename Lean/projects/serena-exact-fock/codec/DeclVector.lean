import ExprVector

/-!
# Environment declaration readout

This readout captures a declaration's header and available expression bodies.
Reconstructing a full kernel environment additionally requires declaration-specific
payloads (for example recursor rules and inductive metadata), dependencies, and
the environment extensions of the original modules.
-/

open Lean

namespace ExactVectors

private def decimalInt (json : Json) : Except String Int := do
  let digits ← json.getStr?
  let some value := digits.toInt? | throw s!"Invalid integer: {digits}"
  unless toString value == digits do
    throw s!"Noncanonical integer: {digits}"
  return value

private def nameSegments (name : Name) (tail : List Json) : List Json :=
  match name with
  | .anonymous => tail
  | .str parent segment =>
    nameSegments parent (Json.arr #[.str "str", .str segment] :: tail)
  | .num parent segment =>
    nameSegments parent (Json.arr #[.str "num", .str (toString segment)] :: tail)

def nameToPacketJson (name : Name) : Json :=
  .arr (nameSegments name []).toArray

def nameOfPacketJson (json : Json) : Except String Name := do
  let segments ← json.getArr?
  segments.foldlM (init := .anonymous) fun parent segment => do
    match ← segment.getArr? with
    | #[.str "str", .str value] => return .str parent value
    | #[.str "num", value] =>
      let number ← decimalInt value
      if number < 0 then throw "Negative name segment" else return .num parent number.toNat
    | _ => throw "Invalid tagged name segment"

def vectorToPacketJson (vector : Array Int) : Json :=
  .arr (vector.map fun coordinate => .str (toString coordinate))

def vectorOfPacketJson (json : Json) : Except String (Array Int) := do
  (← json.getArr?).mapM decimalInt

inductive DeclKind where
  | axiom | definition | theoremValue | opaqueValue
  | quotient | inductiveType | constructor | recursor
  deriving BEq, Repr

namespace DeclKind

def tag : DeclKind → String
  | .axiom => "axiom"
  | .definition => "definition"
  | .theoremValue => "theorem"
  | .opaqueValue => "opaque"
  | .quotient => "quotient"
  | .inductiveType => "inductive"
  | .constructor => "constructor"
  | .recursor => "recursor"

def ofTag : String → Except String DeclKind
  | "axiom" => .ok .axiom
  | "definition" => .ok .definition
  | "theorem" => .ok .theoremValue
  | "opaque" => .ok .opaqueValue
  | "quotient" => .ok .quotient
  | "inductive" => .ok .inductiveType
  | "constructor" => .ok .constructor
  | "recursor" => .ok .recursor
  | other => .error s!"Unknown declaration kind: {other}"

end DeclKind

structure DeclVector where
  name : Name
  universeParameters : List Name
  kind : DeclKind
  type : Array Int
  value : Option (Array Int)
  deriving BEq, Repr

structure DecodedDecl where
  name : Name
  universeParameters : List Name
  kind : DeclKind
  type : Expr
  value : Option Expr

inductive ReferenceRole where
  | type | value
  deriving BEq, Repr

inductive ReferenceForm where
  | constant (levels : List Level)
  | projection (field : Nat)
  deriving BEq, Repr

structure ReferenceEdge where
  source : Name
  target : Name
  role : ReferenceRole
  form : ReferenceForm
  deriving BEq, Repr

namespace DeclVector

private def kindOf : ConstantInfo → DeclKind
  | .axiomInfo _ => .axiom
  | .defnInfo _ => .definition
  | .thmInfo _ => .theoremValue
  | .opaqueInfo _ => .opaqueValue
  | .quotInfo _ => .quotient
  | .inductInfo _ => .inductiveType
  | .ctorInfo _ => .constructor
  | .recInfo _ => .recursor

def encode (info : ConstantInfo) : DeclVector where
  name := info.name
  universeParameters := info.levelParams
  kind := kindOf info
  type := ExprVector.encode info.type
  value := (info.value? (allowOpaque := true)).map ExprVector.encode

def fromEnvironment (env : Environment) (name : Name) : Except String DeclVector :=
  match env.find? name with
  | some info => .ok (encode info)
  | none => .error s!"Unknown Lean declaration: {name}"

def decode (packet : DeclVector) : Except String DecodedDecl := do
  let type ← ExprVector.decode packet.type
  let value ← packet.value.mapM ExprVector.decode
  return ⟨packet.name, packet.universeParameters, packet.kind, type, value⟩

def toPacketJSON (packet : DeclVector) : Json :=
  Json.mkObj [
    ("format", .str "lean-decl-vector/1"),
    ("name", nameToPacketJson packet.name),
    ("universeParameters", .arr (packet.universeParameters.toArray.map nameToPacketJson)),
    ("kind", .str packet.kind.tag),
    ("type", vectorToPacketJson packet.type),
    ("value", (packet.value.map vectorToPacketJson).getD .null)
  ]

def ofPacketJSON (json : Json) : Except String DeclVector := do
  let version ← (← json.getObjVal? "format").getStr?
  unless version == "lean-decl-vector/1" do
    throw s!"Unsupported declaration vector format: {version}"
  let name ← nameOfPacketJson (← json.getObjVal? "name")
  let parameters ← (← (← json.getObjVal? "universeParameters").getArr?).mapM nameOfPacketJson
  let kind ← DeclKind.ofTag (← (← json.getObjVal? "kind").getStr?)
  let type ← vectorOfPacketJson (← json.getObjVal? "type")
  let value ← match ← json.getObjVal? "value" with
    | .null => pure none
    | value => some <$> vectorOfPacketJson value
  let packet := DeclVector.mk name parameters.toList kind type value
  let _ ← packet.decode
  return packet

end DeclVector

namespace DecodedDecl

private def collect (source : Name) (role : ReferenceRole) (expr : Expr)
    (edges : Array ReferenceEdge) : Array ReferenceEdge :=
  match expr with
  | .const name levels => edges.push ⟨source, name, role, .constant levels⟩
  | .app fn arg => collect source role arg (collect source role fn edges)
  | .lam _ domain body _ | .forallE _ domain body _ =>
    collect source role body (collect source role domain edges)
  | .letE _ type value body _ =>
    collect source role body (collect source role value (collect source role type edges))
  | .mdata _ body => collect source role body edges
  | .proj owner field body =>
    collect source role body (edges.push ⟨source, owner, role, .projection field⟩)
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => edges

/-- Direct syntactic reference occurrences in preorder, with the type before the value.
Repeated references and their ordered universe arguments are preserved. A projection
contributes an edge to its owner before traversal of its operand. -/
def references (decl : DecodedDecl) : Array ReferenceEdge :=
  let edges := collect decl.name .type decl.type #[]
  match decl.value with
  | some value => collect decl.name .value value edges
  | none => edges

end DecodedDecl

def DeclVector.references (packet : DeclVector) : Except String (Array ReferenceEdge) :=
  DecodedDecl.references <$> packet.decode

private def levelToPacketJson : Level → Json
  | .zero => .arr #[.str "zero"]
  | .succ level => .arr #[.str "succ", levelToPacketJson level]
  | .max left right => .arr #[.str "max", levelToPacketJson left, levelToPacketJson right]
  | .imax left right => .arr #[.str "imax", levelToPacketJson left, levelToPacketJson right]
  | .param name => .arr #[.str "param", nameToPacketJson name]
  | .mvar id => .arr #[.str "mvar", nameToPacketJson id.name]

def ReferenceEdge.toJson (edge : ReferenceEdge) : Json :=
  let role := match edge.role with | .type => "type" | .value => "value"
  let form := match edge.form with
    | .constant levels => Json.arr #[.str "constant", .arr (levels.toArray.map levelToPacketJson)]
    | .projection field => Json.arr #[.str "projection", .str (toString field)]
  Json.mkObj [
    ("source", nameToPacketJson edge.source),
    ("target", nameToPacketJson edge.target),
    ("role", .str role),
    ("form", form)
  ]

end ExactVectors
