import DeclVectorV2

open Lean ExactVectors

def exportHeldout (moduleName : String) (output : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let moduleName := moduleName.toName
  let env ← importModules #[{ module := moduleName }] {}
  let some idx := env.getModuleIdx? moduleName
    | throw (IO.userError s!"missing module {moduleName}")
  let mut moduleDecls : Array (Name × ConstantInfo) := #[]
  for (name, info) in env.constants do
    if env.getModuleIdxFor? name == some idx then
      moduleDecls := moduleDecls.push (name, info)
  let decls := moduleDecls.qsort (fun a b => a.1.toString < b.1.toString)
  if decls.isEmpty then throw (IO.userError s!"no declarations from {moduleName}")
  let out ← IO.FS.Handle.mk output .write
  let mut treeCoordinates := 0
  let mut dagCoordinates := 0
  let mut dagNodes := 0
  for (_, info) in decls do
    let packet := DeclVectorV2.encode info
    out.putStrLn packet.toPacketJSON.compress
    treeCoordinates := treeCoordinates + (ExprVector.encode info.type).size
    dagCoordinates := dagCoordinates + packet.type.size
    let some typeNodes := ExprVectorV2.nodeCountOf packet.type
      | throw (IO.userError s!"missing DAG count for the type of {info.name}")
    dagNodes := dagNodes + typeNodes
    if let some expression := info.value? (allowOpaque := true) then
      let some coordinates := packet.value
        | throw (IO.userError s!"missing value in packet for {info.name}")
      treeCoordinates := treeCoordinates + (ExprVector.encode expression).size
      dagCoordinates := dagCoordinates + coordinates.size
      let some valueNodes := ExprVectorV2.nodeCountOf coordinates
        | throw (IO.userError s!"missing DAG count for the value of {info.name}")
      dagNodes := dagNodes + valueNodes
  out.flush
  IO.println (Json.mkObj [
    ("declarations", toJson decls.size),
    ("treeCoordinates", toJson treeCoordinates),
    ("dagCoordinates", toJson dagCoordinates),
    ("dagNodes", toJson dagNodes)]).compress

def main (args : List String) : IO Unit := do
  match args with
  | [moduleName, output] => exportHeldout moduleName output
  | _ => throw (IO.userError "usage: ExportHeldout MODULE FILE.jsonl")
