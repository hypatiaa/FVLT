import Lean

open Lean

namespace ExactVectors.ExprVector

private abbrev Writer := StateM (Array Int) Unit

private def putInt (value : Int) : Writer := modify (·.push value)
private def putNat (value : Nat) : Writer := putInt value
private def putBool (value : Bool) : Writer := putNat (if value then 1 else 0)

private def putList (putItem : α → Writer) (items : List α) : Writer := do
  putNat items.length
  for item in items do
    putItem item

private def putString (value : String) : Writer :=
  putList (fun c : Char => putNat c.toNat) value.toList

private def putName : Name → Writer
  | .anonymous => putNat 0
  | .str parent component => do putNat 1; putName parent; putString component
  | .num parent component => do putNat 2; putName parent; putNat component

private def putLevel : Level → Writer
  | .zero => putNat 0
  | .succ u => do putNat 1; putLevel u
  | .max u v => do putNat 2; putLevel u; putLevel v
  | .imax u v => do putNat 3; putLevel u; putLevel v
  | .param name => do putNat 4; putName name
  | .mvar id => do putNat 5; putName id.name

private def putBinder : BinderInfo → Writer
  | .default => putNat 0
  | .implicit => putNat 1
  | .strictImplicit => putNat 2
  | .instImplicit => putNat 3

private def putLiteral : Literal → Writer
  | .natVal value => do putNat 0; putNat value
  | .strVal value => do putNat 1; putString value

private def putSubstring (value : Substring.Raw) : Writer := do
  putString value.str
  putNat value.startPos.byteIdx
  putNat value.stopPos.byteIdx

private def putSourceInfo : SourceInfo → Writer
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

private def putPreresolved : Syntax.Preresolved → Writer
  | .namespace name => do putNat 0; putName name
  | .decl name fields => do putNat 1; putName name; putList putString fields

private partial def putSyntax : Syntax → Writer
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

private def putDataValue : DataValue → Writer
  | .ofString value => do putNat 0; putString value
  | .ofBool value => do putNat 1; putBool value
  | .ofName value => do putNat 2; putName value
  | .ofNat value => do putNat 3; putNat value
  | .ofInt value => do putNat 4; putInt value
  | .ofSyntax value => do putNat 5; putSyntax value

private def putMetadata (data : MData) : Writer :=
  putList (fun (key, value) => do putName key; putDataValue value) data.entries

private def putExpr : Expr → Writer
  | .bvar index => do putNat 0; putNat index
  | .fvar id => do putNat 1; putName id.name
  | .mvar id => do putNat 2; putName id.name
  | .sort u => do putNat 3; putLevel u
  | .const name us => do putNat 4; putName name; putList putLevel us
  | .app fn arg => do putNat 5; putExpr fn; putExpr arg
  | .lam name type body binder => do
      putNat 6
      putName name
      putExpr type
      putExpr body
      putBinder binder
  | .forallE name type body binder => do
      putNat 7
      putName name
      putExpr type
      putExpr body
      putBinder binder
  | .letE name type value body nondep => do
      putNat 8
      putName name
      putExpr type
      putExpr value
      putExpr body
      putBool nondep
  | .lit value => do putNat 9; putLiteral value
  | .mdata data expr => do putNat 10; putMetadata data; putExpr expr
  | .proj name index expr => do putNat 11; putName name; putNat index; putExpr expr

private abbrev Reader := StateT (List Int) (Except String)

private def getInt : Reader Int := do
  match ← get with
  | [] => throw "Unexpected end of expression vector"
  | value :: rest => set rest; pure value

private def getNat : Reader Nat := do
  let value ← getInt
  if value < 0 then
    throw "Expected a nonnegative entry"
  else
    pure value.toNat

private def unknown (kind : String) (tag : Nat) : Reader α :=
  throw s!"Unknown {kind} tag {tag}"

private def getBool : Reader Bool := do
  match ← getNat with
  | 0 => pure false
  | 1 => pure true
  | tag => unknown "Boolean" tag

private def getItems (getItem : Reader α) : Nat → List α → Reader (List α)
  | 0, acc => pure acc.reverse
  | remaining + 1, acc => do
      let item ← getItem
      getItems getItem remaining (item :: acc)

private def getList (getItem : Reader α) : Reader (List α) := do
  getItems getItem (← getNat) []

private def getChar : Reader Char := do
  let value ← getNat
  if value < 0xD800 || (0xDFFF < value && value < 0x110000) then
    pure (Char.ofNat value)
  else
    throw s!"Invalid Unicode scalar {value}"

private def getString : Reader String := do
  return String.ofList (← getList getChar)

private partial def getName (_unit : Unit) : Reader Name := do
  match ← getNat with
  | 0 => pure .anonymous
  | 1 => return .str (← getName ()) (← getString)
  | 2 => return .num (← getName ()) (← getNat)
  | tag => unknown "name" tag

private partial def getLevel (_unit : Unit) : Reader Level := do
  match ← getNat with
  | 0 => pure .zero
  | 1 => return .succ (← getLevel ())
  | 2 => return .max (← getLevel ()) (← getLevel ())
  | 3 => return .imax (← getLevel ()) (← getLevel ())
  | 4 => return .param (← getName ())
  | 5 => return .mvar ⟨← getName ()⟩
  | tag => unknown "level" tag

private def getBinder : Reader BinderInfo := do
  match ← getNat with
  | 0 => pure .default
  | 1 => pure .implicit
  | 2 => pure .strictImplicit
  | 3 => pure .instImplicit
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
  | 0 => pure .none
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
  | 0 => pure .missing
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

private partial def getExpr (_unit : Unit) : Reader Expr := do
  match ← getNat with
  | 0 => return .bvar (← getNat)
  | 1 => return .fvar ⟨← getName ()⟩
  | 2 => return .mvar ⟨← getName ()⟩
  | 3 => return .sort (← getLevel ())
  | 4 => return .const (← getName ()) (← getList (getLevel ()))
  | 5 => return .app (← getExpr ()) (← getExpr ())
  | 6 => return .lam (← getName ()) (← getExpr ()) (← getExpr ()) (← getBinder)
  | 7 => return .forallE (← getName ()) (← getExpr ()) (← getExpr ()) (← getBinder)
  | 8 => return .letE (← getName ()) (← getExpr ()) (← getExpr ()) (← getExpr ()) (← getBool)
  | 9 => return .lit (← getLiteral)
  | 10 => return .mdata (← getMetadata) (← getExpr ())
  | 11 => return .proj (← getName ()) (← getNat) (← getExpr ())
  | tag => unknown "expression" tag

/-- Version 1 expression syntax, including metadata entries and their order.
    The vector is a preorder stream with constructor tags and counted sequences. -/
def encode (expr : Expr) : Array Int :=
  ((putExpr expr).run #[1]).2

/-- Decode expression syntax. Identifier fields retain their names.
    Resolving them requires the surrounding environment and contexts. -/
def decode (vector : Array Int) : Except String Expr := do
  match vector.toList with
  | 1 :: entries =>
      let (expr, rest) ← (getExpr ()).run entries
      if rest.isEmpty then pure expr else throw "Trailing expression vector entries"
  | _ => throw "Expected expression vector schema version 1"

end ExactVectors.ExprVector

namespace ExactVectors.ExprVector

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

private def fixtureCheck : Bool :=
  let simple := Expr.proj (.str .anonymous "é") 15 (.bvar 9)
  let golden := #[1, 11, 1, 0, 1, 233, 15, 0, 9]
  let rejected := [
    (#[] : Array Int), #[2, 0, 9], #[1, 20], #[1, 0, -9], #[1, 0, 9, 9],
    #[1, 9, 1, 1, 0xD800], #[1, 9, 1, 2 ^ 200, 97]]
  let roundTrips := [coverageFixture, simple, .lam `x (.sort .zero) (.bvar 0) .default,
    .forallE `x (.sort .zero) (.bvar 0) .implicit]
  encode simple == golden &&
    roundTrips.all (fun expr =>
      match decode (encode expr) with
      | .ok decoded => encode decoded == encode expr
      | .error _ => false) &&
    rejected.all (fun malformed =>
      match decode malformed with
      | .error _ => true
      | .ok _ => false)

#eval do
  unless fixtureCheck do
    throw (IO.userError "Lean expression vector fixtures failed")
  IO.println "Lean expression vector fixtures passed"

end ExactVectors.ExprVector
