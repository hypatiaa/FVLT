import ExprVector

open Lean

namespace ExactVectors.KernelPayload

private abbrev Writer := StateM (Array Int) Unit
private abbrev Reader := StateT (List Int) (Except String)

private def putInt (value : Int) : Writer := modify (·.push value)
private def putNat (value : Nat) : Writer := putInt value
private def putBool (value : Bool) : Writer := putNat (if value then 1 else 0)

private def putList (putItem : α → Writer) (items : List α) : Writer := do
  putNat items.length
  for item in items do
    putItem item

private def getInt : Reader Int := do
  match ← get with
  | [] => throw "Unexpected end of kernel payload"
  | value :: rest => set rest; pure value

private def getNat : Reader Nat := do
  let value ← getInt
  if value < 0 then
    throw "Expected a nonnegative entry"
  else
    pure value.toNat

private def invalidTag (kind : String) (tag : Nat) : Reader α :=
  throw s!"Unknown {kind} tag {tag}"

private def getBool : Reader Bool := do
  match ← getNat with
  | 0 => pure false
  | 1 => pure true
  | tag => invalidTag "Boolean" tag

private def getItems (getItem : Reader α) : Nat → List α → Reader (List α)
  | 0, acc => pure acc.reverse
  | remaining + 1, acc => do
      let value ← getItem
      getItems getItem remaining (value :: acc)

private def getList (getItem : Reader α) : Reader (List α) := do
  getItems getItem (← getNat) []

private def putExpr (expr : Expr) : Writer :=
  putList putInt (ExprVector.encode expr).toList

private def getExpr : Reader Expr := do
  let vector ← getList getInt
  match ExprVector.decode vector.toArray with
  | .ok expr => pure expr
  | .error reason => throw s!"Expression frame: {reason}"

-- Reuse the expression codec's structural Name representation.
private def putName (name : Name) : Writer := putExpr (.const name [])

private def getName : Reader Name := do
  match ← getExpr with
  | .const name [] => pure name
  | _ => throw "Expected a name frame"

private def putNames : List Name → Writer := putList putName
private def getNames : Reader (List Name) := getList getName

private def putHints : ReducibilityHints → Writer
  | .opaque => putNat 0
  | .abbrev => putNat 1
  | .regular height => do putNat 2; putNat height.toNat

private def getHints : Reader ReducibilityHints := do
  match ← getNat with
  | 0 => pure .opaque
  | 1 => pure .abbrev
  | 2 =>
    let height ← getNat
    if height < 2 ^ 32 then pure (.regular height.toUInt32)
    else throw "Reducibility height exceeds UInt32"
  | tag => invalidTag "reducibility hint" tag

private def putSafety : DefinitionSafety → Writer
  | .unsafe => putNat 0
  | .safe => putNat 1
  | .partial => putNat 2

private def getSafety : Reader DefinitionSafety := do
  match ← getNat with
  | 0 => pure .unsafe
  | 1 => pure .safe
  | 2 => pure .partial
  | tag => invalidTag "definition safety" tag

private def putQuotKind : QuotKind → Writer
  | .type => putNat 0
  | .ctor => putNat 1
  | .lift => putNat 2
  | .ind => putNat 3

private def getQuotKind : Reader QuotKind := do
  match ← getNat with
  | 0 => pure .type
  | 1 => pure .ctor
  | 2 => pure .lift
  | 3 => pure .ind
  | tag => invalidTag "quotient kind" tag

private def putConstantVal (v : ConstantVal) : Writer := do
  putName v.name
  putNames v.levelParams
  putExpr v.type

private def getConstantVal : Reader ConstantVal := do
  return {
    name := ← getName
    levelParams := ← getNames
    type := ← getExpr
  }

private def putAxiomVal (v : AxiomVal) : Writer := do
  putConstantVal v.toConstantVal
  putBool v.isUnsafe

private def getAxiomVal : Reader AxiomVal := do
  return {
    toConstantVal := ← getConstantVal
    isUnsafe := ← getBool
  }

private def putDefinitionVal (v : DefinitionVal) : Writer := do
  putConstantVal v.toConstantVal
  putExpr v.value
  putHints v.hints
  putSafety v.safety
  putNames v.all

private def getDefinitionVal : Reader DefinitionVal := do
  return {
    toConstantVal := ← getConstantVal
    value := ← getExpr
    hints := ← getHints
    safety := ← getSafety
    all := ← getNames
  }

private def putTheoremVal (v : TheoremVal) : Writer := do
  putConstantVal v.toConstantVal
  putExpr v.value
  putNames v.all

private def getTheoremVal : Reader TheoremVal := do
  return {
    toConstantVal := ← getConstantVal
    value := ← getExpr
    all := ← getNames
  }

private def putOpaqueVal (v : OpaqueVal) : Writer := do
  putConstantVal v.toConstantVal
  putExpr v.value
  putBool v.isUnsafe
  putNames v.all

private def getOpaqueVal : Reader OpaqueVal := do
  return {
    toConstantVal := ← getConstantVal
    value := ← getExpr
    isUnsafe := ← getBool
    all := ← getNames
  }

private def putConstructor (v : Constructor) : Writer := do
  putName v.name
  putExpr v.type

private def getConstructor : Reader Constructor := do
  return {
    name := ← getName
    type := ← getExpr
  }

private def putInductiveType (v : InductiveType) : Writer := do
  putName v.name
  putExpr v.type
  putList putConstructor v.ctors

private def getInductiveType : Reader InductiveType := do
  return {
    name := ← getName
    type := ← getExpr
    ctors := ← getList getConstructor
  }

private def putQuotVal (v : QuotVal) : Writer := do
  putConstantVal v.toConstantVal
  putQuotKind v.kind

private def getQuotVal : Reader QuotVal := do
  return {
    toConstantVal := ← getConstantVal
    kind := ← getQuotKind
  }

private def putInductiveVal (v : InductiveVal) : Writer := do
  putConstantVal v.toConstantVal
  putNat v.numParams
  putNat v.numIndices
  putNames v.all
  putNames v.ctors
  putNat v.numNested
  putBool v.isRec
  putBool v.isUnsafe
  putBool v.isReflexive

private def getInductiveVal : Reader InductiveVal := do
  return {
    toConstantVal := ← getConstantVal
    numParams := ← getNat
    numIndices := ← getNat
    all := ← getNames
    ctors := ← getNames
    numNested := ← getNat
    isRec := ← getBool
    isUnsafe := ← getBool
    isReflexive := ← getBool
  }

private def putConstructorVal (v : ConstructorVal) : Writer := do
  putConstantVal v.toConstantVal
  putName v.induct
  putNat v.cidx
  putNat v.numParams
  putNat v.numFields
  putBool v.isUnsafe

private def getConstructorVal : Reader ConstructorVal := do
  return {
    toConstantVal := ← getConstantVal
    induct := ← getName
    cidx := ← getNat
    numParams := ← getNat
    numFields := ← getNat
    isUnsafe := ← getBool
  }

private def putRecursorRule (v : RecursorRule) : Writer := do
  putName v.ctor
  putNat v.nfields
  putExpr v.rhs

private def getRecursorRule : Reader RecursorRule := do
  return {
    ctor := ← getName
    nfields := ← getNat
    rhs := ← getExpr
  }

private def putRecursorVal (v : RecursorVal) : Writer := do
  putConstantVal v.toConstantVal
  putNames v.all
  putNat v.numParams
  putNat v.numIndices
  putNat v.numMotives
  putNat v.numMinors
  putList putRecursorRule v.rules
  putBool v.k
  putBool v.isUnsafe

private def getRecursorVal : Reader RecursorVal := do
  return {
    toConstantVal := ← getConstantVal
    all := ← getNames
    numParams := ← getNat
    numIndices := ← getNat
    numMotives := ← getNat
    numMinors := ← getNat
    rules := ← getList getRecursorRule
    k := ← getBool
    isUnsafe := ← getBool
  }

private def putDeclaration : Declaration → Writer
  | .axiomDecl v => do putNat 0; putAxiomVal v
  | .defnDecl v => do putNat 1; putDefinitionVal v
  | .thmDecl v => do putNat 2; putTheoremVal v
  | .opaqueDecl v => do putNat 3; putOpaqueVal v
  | .quotDecl => putNat 4
  | .mutualDefnDecl defns => do putNat 5; putList putDefinitionVal defns
  | .inductDecl lparams nparams types isUnsafe => do
    putNat 6
    putNames lparams
    putNat nparams
    putList putInductiveType types
    putBool isUnsafe

private def getDeclaration : Reader Declaration := do
  match ← getNat with
  | 0 => return .axiomDecl (← getAxiomVal)
  | 1 => return .defnDecl (← getDefinitionVal)
  | 2 => return .thmDecl (← getTheoremVal)
  | 3 => return .opaqueDecl (← getOpaqueVal)
  | 4 => pure .quotDecl
  | 5 => return .mutualDefnDecl (← getList getDefinitionVal)
  | 6 => return .inductDecl (← getNames) (← getNat) (← getList getInductiveType) (← getBool)
  | tag => invalidTag "declaration" tag

private def putConstantInfo : ConstantInfo → Writer
  | .axiomInfo v => do putNat 0; putAxiomVal v
  | .defnInfo v => do putNat 1; putDefinitionVal v
  | .thmInfo v => do putNat 2; putTheoremVal v
  | .opaqueInfo v => do putNat 3; putOpaqueVal v
  | .quotInfo v => do putNat 4; putQuotVal v
  | .inductInfo v => do putNat 5; putInductiveVal v
  | .ctorInfo v => do putNat 6; putConstructorVal v
  | .recInfo v => do putNat 7; putRecursorVal v

private def getConstantInfo : Reader ConstantInfo := do
  match ← getNat with
  | 0 => return .axiomInfo (← getAxiomVal)
  | 1 => return .defnInfo (← getDefinitionVal)
  | 2 => return .thmInfo (← getTheoremVal)
  | 3 => return .opaqueInfo (← getOpaqueVal)
  | 4 => return .quotInfo (← getQuotVal)
  | 5 => return .inductInfo (← getInductiveVal)
  | 6 => return .ctorInfo (← getConstructorVal)
  | 7 => return .recInfo (← getRecursorVal)
  | tag => invalidTag "constant info" tag

private def readPayload (family : Int) (readValue : Reader α) (vector : Array Int) :
    Except String α := do
  match vector.toList with
  | 1 :: kind :: entries =>
    if kind != family then
      throw "Unexpected kernel payload family"
    let (value, rest) ← readValue.run entries
    if rest.isEmpty then pure value else throw "Trailing kernel payload entries"
  | _ => throw "Expected kernel payload schema version 1"

/-- Encode a declaration as submitted to Lean's kernel, including its block boundaries. -/
def encode (value : Declaration) : Array Int :=
  ((putDeclaration value).run #[1, 0]).2

/-- Reconstruct the raw declaration payload for subsequent checking in a Lean environment. -/
def decode (vector : Array Int) : Except String Declaration :=
  readPayload 0 getDeclaration vector

/-- Encode all fields of one environment entry, including generated recursor rules. -/
def encodeConstantInfo (value : ConstantInfo) : Array Int :=
  ((putConstantInfo value).run #[1, 1]).2

/-- Reconstruct a recorded environment entry. This does not add it to an environment. -/
def decodeConstantInfo (vector : Array Int) : Except String ConstantInfo :=
  readPayload 1 getConstantInfo vector

end ExactVectors.KernelPayload

namespace ExactVectors.KernelPayload

private def fixtureConstant : ConstantVal := {
  name := .num (.str .anonymous "κ") 15
  levelParams := [`u, `v]
  type := .sort (.max (.param `u) (.param `v))
}

private def fixtureDefinition : DefinitionVal := {
  toConstantVal := fixtureConstant
  value := .lit (.natVal (2 ^ 100))
  safety := .partial
  hints := .regular 4294967295
  all := [fixtureConstant.name, `next]
}

private def hasRoundTrip (write : α → Array Int) (read : Array Int → Except String α)
    (value : α) : Bool :=
  match read (write value) with
  | .ok decoded => write decoded == write value
  | .error _ => false

#eval do
  let declarations : List Declaration := [
    .axiomDecl ⟨fixtureConstant, true⟩,
    .defnDecl {fixtureDefinition with safety := .safe},
    .thmDecl ⟨fixtureConstant, .const `proof [], [`first, `second]⟩,
    .opaqueDecl ⟨fixtureConstant, .lit (.strVal "🧮"), false, [`g]⟩,
    .quotDecl,
    .mutualDefnDecl [
      {fixtureDefinition with safety := .unsafe, hints := .opaque},
      {fixtureDefinition with name := `next, hints := .abbrev},
      fixtureDefinition],
    .inductDecl [`u] 2 [
      ⟨`Tree, .sort (.param `u), [⟨`Tree.leaf, .const `Tree [.param `u]⟩]⟩,
      ⟨`Forest, .sort (.param `u), []⟩] true]
  unless declarations.all (hasRoundTrip encode decode) && encode .quotDecl == #[1, 0, 4] do
    throw (IO.userError "Kernel declaration payload fixture failed")
  let malformed := [#[1, 1, 4], #[1, 0, 4, 0], #[1, 0, 5, 2 ^ 100], #[1, 0, 7]]
  unless malformed.all (fun data => match decode data with
    | .error _ => true
    | .ok _ => false) do
    throw (IO.userError "Kernel payload accepted malformed input")
  IO.println "All seven kernel declaration payload fixtures passed"

private opaque fixtureOpaque : Nat := 3

run_cmd do
  let env ← getEnv
  for name in [``Classical.choice, ``Nat.add, ``Nat.add_comm, ``fixtureOpaque,
      ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Nat, ``Nat.succ, ``Nat.rec] do
    let some value := env.find? name | throwError "Missing fixture {name}"
    unless hasRoundTrip encodeConstantInfo decodeConstantInfo value do
      throwError "Environment payload round trip failed for {name}"
  let some (.recInfo natRec) := env.find? ``Nat.rec | throwError "Missing Nat.rec payload"
  match ← ofExcept (decodeConstantInfo (encodeConstantInfo (.recInfo natRec))) with
  | .recInfo decoded =>
    unless decoded.rules.map (·.ctor) == [``Nat.zero, ``Nat.succ] &&
        decoded.rules.map (·.nfields) == [0, 1] &&
        decoded.rules.map (fun rule => ExprVector.encode rule.rhs) ==
          natRec.rules.map (fun rule => ExprVector.encode rule.rhs) do
      throwError "Nat.rec reduction rules changed"
  | _ => throwError "Nat.rec payload changed kind"
  let name := `ExactVectors.KernelPayload.checkedFixture
  let original : Declaration := .defnDecl {
    name
    levelParams := []
    type := .const ``Nat []
    value := .lit (.natVal 12)
    hints := .regular 1
    safety := .safe
  }
  let transported ← ofExcept (decode (encode original))
  let .ok checked := env.addDeclCore 1000000 1000 transported none
    | throwError "Kernel rejected the round-tripped definition"
  unless (checked.find? name).isSome do
    throwError "Kernel replay did not create the definition"
  let typeName := `ExactVectors.KernelPayload.CheckedInductive
  let ctorName := Name.str typeName "unit"
  let originalBlock := Declaration.inductDecl [] 0 [
    ⟨typeName, .sort (.succ .zero), [⟨ctorName, .const typeName []⟩]⟩] false
  let transportedBlock ← ofExcept (decode (encode originalBlock))
  let .ok checkedBlock := checked.addDeclCore 1000000 1000 transportedBlock none
    | throwError "Kernel rejected the round-tripped inductive block"
  let some (.ctorInfo decodedCtor) := checkedBlock.find? ctorName
    | throwError "Kernel replay did not create the constructor"
  unless decodedCtor.induct == typeName &&
      (checkedBlock.find? (Name.str typeName "rec")).isSome do
    throwError "Kernel replay did not create the expected inductive entries"
  logInfo "Environment payloads and decoded declaration kernel checks passed"

end ExactVectors.KernelPayload
