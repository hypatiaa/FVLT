import Lean

open Lean

namespace ExactVectors.ExprVectorV2

private structure EncodeState where
  memo : ExprStructMap Nat := {}
  nodes : Array Int := #[]
  nextId : Nat := 0

private abbrev Encoder := StateM EncodeState

private def putInt (value : Int) : Encoder Unit :=
  modify fun st => { st with nodes := st.nodes.push value }

private def putNat (value : Nat) : Encoder Unit :=
  putInt value

private def putBool (value : Bool) : Encoder Unit :=
  putNat (if value then 1 else 0)

private def putList (putItem : α → Encoder Unit) (items : List α) : Encoder Unit := do
  putNat items.length
  for item in items do
    putItem item

private def putString (value : String) : Encoder Unit :=
  putList (fun c : Char => putNat c.toNat) value.toList

private def putName : Name → Encoder Unit
  | .anonymous => putNat 0
  | .str parent component => do putNat 1; putName parent; putString component
  | .num parent component => do putNat 2; putName parent; putNat component

private def putLevel : Level → Encoder Unit
  | .zero => putNat 0
  | .succ u => do putNat 1; putLevel u
  | .max u v => do putNat 2; putLevel u; putLevel v
  | .imax u v => do putNat 3; putLevel u; putLevel v
  | .param name => do putNat 4; putName name
  | .mvar id => do putNat 5; putName id.name

private def putBinder : BinderInfo → Encoder Unit
  | .default => putNat 0
  | .implicit => putNat 1
  | .strictImplicit => putNat 2
  | .instImplicit => putNat 3

private def putLiteral : Literal → Encoder Unit
  | .natVal value => do putNat 0; putNat value
  | .strVal value => do putNat 1; putString value

private def putSubstring (value : Substring.Raw) : Encoder Unit := do
  putString value.str
  putNat value.startPos.byteIdx
  putNat value.stopPos.byteIdx

private def putSourceInfo : SourceInfo → Encoder Unit
  | .none => putNat 0
  | .original leading pos trailing endPos => do
      putNat 1
      putSubstring leading
      putNat pos.byteIdx
      putSubstring trailing
      putNat endPos.byteIdx
  | .synthetic pos endPos canonical => do
      putNat 2
      putNat pos.byteIdx
      putNat endPos.byteIdx
      putBool canonical

private def putPreresolved : Syntax.Preresolved → Encoder Unit
  | .namespace name => do putNat 0; putName name
  | .decl name fields => do putNat 1; putName name; putList putString fields

private partial def putSyntax : Syntax → Encoder Unit
  | .missing => putNat 0
  | .node info kind args => do
      putNat 1
      putSourceInfo info
      putName kind
      putList putSyntax args.toList
  | .atom info value => do putNat 2; putSourceInfo info; putString value
  | .ident info raw value preresolved => do
      putNat 3
      putSourceInfo info
      putSubstring raw
      putName value
      putList putPreresolved preresolved

private def putDataValue : DataValue → Encoder Unit
  | .ofString value => do putNat 0; putString value
  | .ofBool value => do putNat 1; putBool value
  | .ofName value => do putNat 2; putName value
  | .ofNat value => do putNat 3; putNat value
  | .ofInt value => do putNat 4; putInt value
  | .ofSyntax value => do putNat 5; putSyntax value

private def putMetadata (data : MData) : Encoder Unit :=
  putList (fun (key, value) => do putName key; putDataValue value) data.entries

private partial def internExpr (expr : Expr) : Encoder Nat := do
  let st ← get
  if let some id := st.memo.get? ⟨expr⟩ then
    return id
  match expr with
  | .bvar index =>
      let st ← get
      let id := st.nextId
      putNat 0; putNat index
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .fvar fid =>
      let st ← get
      let id := st.nextId
      putNat 1; putName fid.name
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .mvar mid =>
      let st ← get
      let id := st.nextId
      putNat 2; putName mid.name
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .sort u =>
      let st ← get
      let id := st.nextId
      putNat 3; putLevel u
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .const name us =>
      let st ← get
      let id := st.nextId
      putNat 4; putName name; putList putLevel us
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .app fn arg =>
      let fnId ← internExpr fn
      let argId ← internExpr arg
      let st ← get
      let id := st.nextId
      putNat 5; putNat fnId; putNat argId
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .lam name type body binder =>
      let typeId ← internExpr type
      let bodyId ← internExpr body
      let st ← get
      let id := st.nextId
      putNat 6; putName name; putNat typeId; putNat bodyId; putBinder binder
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .forallE name type body binder =>
      let typeId ← internExpr type
      let bodyId ← internExpr body
      let st ← get
      let id := st.nextId
      putNat 7; putName name; putNat typeId; putNat bodyId; putBinder binder
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .letE name type value body nondep =>
      let typeId ← internExpr type
      let valId ← internExpr value
      let bodyId ← internExpr body
      let st ← get
      let id := st.nextId
      putNat 8; putName name; putNat typeId; putNat valId; putNat bodyId; putBool nondep
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .lit value =>
      let st ← get
      let id := st.nextId
      putNat 9; putLiteral value
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .mdata data body =>
      let bodyId ← internExpr body
      let st ← get
      let id := st.nextId
      putNat 10; putMetadata data; putNat bodyId
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id
  | .proj name index body =>
      let bodyId ← internExpr body
      let st ← get
      let id := st.nextId
      putNat 11; putName name; putNat index; putNat bodyId
      modify fun s => { s with memo := s.memo.insert ⟨expr⟩ id, nextId := id + 1 }
      return id

/-- Version 2 DAG-interned expression vector:
    `#[2, nodeCount, ...topologically ordered nodes..., rootId]`.
    Every shared subexpression (by strict `Expr.equal`) is emitted once; every child
    index refers strictly to an earlier node (`childId < i`). -/
def encode (expr : Expr) : Array Int :=
  let (rootId, st) := (internExpr expr).run {}
  let header : Array Int := #[2, Int.ofNat st.nextId]
  (header ++ st.nodes).push (Int.ofNat rootId)

def nodeCountOf (vector : Array Int) : Option Nat :=
  if vector.size >= 2 && vector[0]! == 2 && vector[1]! >= 1 then
    some vector[1]!.toNat
  else
    none

private structure DecodeState where
  entries : Array Int
  pos : Nat := 0

private abbrev Reader := StateT DecodeState (Except String)

private def getInt : Reader Int := do
  let st ← get
  if h : st.pos < st.entries.size then
    let v := st.entries[st.pos]
    set { st with pos := st.pos + 1 }
    return v
  else
    throw "Unexpected end of expression vector v2"

private def getNat : Reader Nat := do
  let v ← getInt
  if v < 0 then
    throw "Expected a nonnegative entry"
  else
    return v.toNat

private def unknown (kind : String) (tag : Nat) : Reader α :=
  throw s!"Unknown {kind} tag {tag}"

private def getBool : Reader Bool := do
  match ← getNat with
  | 0 => return false
  | 1 => return true
  | tag => unknown "Boolean" tag

private def getList (getItem : Reader α) : Reader (List α) := do
  let count ← getNat
  let mut acc : Array α := Array.mkEmpty count
  for _ in [:count] do
    acc := acc.push (← getItem)
  return acc.toList

private def getChar : Reader Char := do
  let value ← getNat
  if value < 0xD800 || (0xDFFF < value && value < 0x110000) then
    return Char.ofNat value
  else
    throw s!"Invalid Unicode scalar {value}"

private def getString : Reader String := do
  return String.ofList (← getList getChar)

private partial def getName (_unit : Unit) : Reader Name := do
  match ← getNat with
  | 0 => return .anonymous
  | 1 => return .str (← getName ()) (← getString)
  | 2 => return .num (← getName ()) (← getNat)
  | tag => unknown "name" tag

private partial def getLevel (_unit : Unit) : Reader Level := do
  match ← getNat with
  | 0 => return .zero
  | 1 => return .succ (← getLevel ())
  | 2 => return .max (← getLevel ()) (← getLevel ())
  | 3 => return .imax (← getLevel ()) (← getLevel ())
  | 4 => return .param (← getName ())
  | 5 => return .mvar ⟨← getName ()⟩
  | tag => unknown "level" tag

private def getBinder : Reader BinderInfo := do
  match ← getNat with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | tag => unknown "binder" tag

private def getLiteral : Reader Literal := do
  match ← getNat with
  | 0 => return .natVal (← getNat)
  | 1 => return .strVal (← getString)
  | tag => unknown "literal" tag

private def getPosition : Reader String.Pos.Raw := do
  return ⟨← getNat⟩

private def getSubstring : Reader Substring.Raw := do
  return ⟨← getString, ← getPosition, ← getPosition⟩

private def getSourceInfo : Reader SourceInfo := do
  match ← getNat with
  | 0 => return .none
  | 1 => return .original (← getSubstring) (← getPosition) (← getSubstring) (← getPosition)
  | 2 => return .synthetic (← getPosition) (← getPosition) (← getBool)
  | tag => unknown "source information" tag

private def getPreresolved : Reader Syntax.Preresolved := do
  match ← getNat with
  | 0 => return .namespace (← getName ())
  | 1 => return .decl (← getName ()) (← getList getString)
  | tag => unknown "preresolution" tag

private partial def getSyntax (_unit : Unit) : Reader Syntax := do
  match ← getNat with
  | 0 => return .missing
  | 1 =>
      let info ← getSourceInfo
      let kind ← getName ()
      let args ← getList (getSyntax ())
      return .node info kind args.toArray
  | 2 => return .atom (← getSourceInfo) (← getString)
  | 3 =>
      return .ident (← getSourceInfo) (← getSubstring) (← getName ()) (← getList getPreresolved)
  | tag => unknown "syntax" tag

private def getDataValue : Reader DataValue := do
  match ← getNat with
  | 0 => return .ofString (← getString)
  | 1 => return .ofBool (← getBool)
  | 2 => return .ofName (← getName ())
  | 3 => return .ofNat (← getNat)
  | 4 => return .ofInt (← getInt)
  | 5 => return .ofSyntax (← getSyntax ())
  | tag => unknown "metadata value" tag

private def getMetadata : Reader MData := do
  return ⟨← getList (do return (← getName (), ← getDataValue))⟩

private def getNodeRef (table : Array Expr) : Reader Expr := do
  let idx ← getNat
  if h : idx < table.size then
    return table[idx]
  else
    throw s!"DAG child index {idx} out of bounds for table size {table.size}"

private def decodeNode (table : Array Expr) : Reader Expr := do
  match ← getNat with
  | 0 => return .bvar (← getNat)
  | 1 => return .fvar ⟨← getName ()⟩
  | 2 => return .mvar ⟨← getName ()⟩
  | 3 => return .sort (← getLevel ())
  | 4 => return .const (← getName ()) (← getList (getLevel ()))
  | 5 => return .app (← getNodeRef table) (← getNodeRef table)
  | 6 => return .lam (← getName ()) (← getNodeRef table) (← getNodeRef table) (← getBinder)
  | 7 => return .forallE (← getName ()) (← getNodeRef table) (← getNodeRef table) (← getBinder)
  | 8 =>
      return .letE
        (← getName ())
        (← getNodeRef table)
        (← getNodeRef table)
        (← getNodeRef table)
        (← getBool)
  | 9 => return .lit (← getLiteral)
  | 10 => return .mdata (← getMetadata) (← getNodeRef table)
  | 11 => return .proj (← getName ()) (← getNat) (← getNodeRef table)
  | tag => unknown "expression" tag

/-- Flat non-recursive DAG decoder for `ExprVector` schema version 2. -/
def decode (vector : Array Int) : Except String Expr := do
  let action : Reader Expr := do
    let version ← getNat
    unless version == 2 do
      throw s!"Expected expression vector schema version 2, got {version}"
    let nodeCount ← getNat
    if nodeCount == 0 then
      throw "Expression vector v2 must contain at least 1 node"
    let mut table : Array Expr := Array.mkEmpty nodeCount
    for _ in [:nodeCount] do
      let node ← decodeNode table
      table := table.push node
    let root ← getNodeRef table
    let st ← get
    unless st.pos == st.entries.size do
      throw "Trailing expression vector v2 entries"
    return root
  let (expr, _) ← action.run { entries := vector }
  return expr

end ExactVectors.ExprVectorV2

namespace ExactVectors.ExprVectorV2

private def coverageFixture : Expr :=
  let identName : Name := .num (.str .anonymous "α.🧮") 17
  let raw : Substring.Raw := ⟨"1 α.🧮 2", ⟨2⟩, ⟨9⟩⟩
  let syntaxValue : Syntax := .node (.synthetic ⟨10⟩ ⟨20⟩ true) identName #[
    .missing,
    .atom (.original raw ⟨7⟩ raw ⟨8⟩) "©",
    .ident .none raw identName [.namespace identName, .decl `Nat.add ["left", "right"]]]
  let metadata : MData := ⟨[
    (`k, .ofString "Ω"),
    (`k, .ofBool true),
    (`name, .ofName identName),
    (`nat, .ofNat (2 ^ 160)),
    (`int, .ofInt (-(2 ^ 150))),
    (`syntax, .ofSyntax syntaxValue)]⟩
  let level := Level.imax (.max .zero (.succ (.param identName))) (.mvar ⟨`meta⟩)
  .mdata metadata
    (.letE identName (.sort level) (.lit (.natVal (2 ^ 200)))
      (.lam `x (.fvar ⟨identName⟩)
        (.forallE `x (.mvar ⟨identName⟩)
          (.app (.proj `Prod 1 (.app (.const `id [level, .zero]) (.bvar 0)))
            (.lit (.strVal "😺"))) .strictImplicit) .instImplicit)
      true)

private def diamondDag (depth : Nat) : Expr :=
  let rec go : Nat → Expr → Expr
    | 0, acc => acc
    | n + 1, acc => go n (.app acc acc)
  go depth (.const `Nat.zero [])

private def selfCheck : Bool :=
  let diamond := diamondDag 22
  let dVec := encode diamond
  let dCheck := match decode dVec with
    | .ok dDec => dDec.equal diamond && nodeCountOf dVec == some 23
    | .error _ => false
  let fixtures := [coverageFixture, .lam `x (.sort .zero) (.bvar 0) .default,
    .forallE `x (.sort .zero) (.bvar 0) .implicit]
  let fixCheck := fixtures.all fun e =>
    let v := encode e
    match decode v with
    | .ok dec => dec.equal e && encode dec == v
    | .error _ => false
  let rejected : List (Array Int) := [
    #[],
    #[1, 0, 0],                   -- wrong version
    #[2, 0, 0],                   -- nodeCount = 0
    #[2, 1, 5, 0, 0, 0],          -- forward self-reference childId >= i
    #[2, 1, 0, 0, 1],             -- rootId >= nodeCount
    #[2, 1, 0, 0, 0, 99],         -- trailing entry
    #[2, 1, 9, 1, 1, 0xD800, 0]   -- UTF-16 surrogate
  ]
  let rejCheck := rejected.all fun bad =>
    match decode bad with
    | .error _ => true
    | .ok _ => false
  dCheck && fixCheck && rejCheck

#eval do
  unless selfCheck do
    throw (IO.userError "Lean expression vector v2 fixtures failed")
  IO.println "Lean expression vector v2 fixtures passed"

end ExactVectors.ExprVectorV2
