import Lean
open Lean
def traceChoice (env : Environment) (root : Name) : IO Unit := do
  let mut seen : NameSet := {}
  let mut todo := #[[root]]
  let mut i := 0
  while i < todo.size do
    let path := todo[i]!
    i := i+1
    let n := path.head!
    if n == ``Classical.choice then
      IO.println (String.intercalate " -> " (path.reverse.map toString))
      return
    if let some c := env.find? n then
      for m in (c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]) do
        unless seen.contains m do
          seen := seen.insert m
          todo := todo.push (m :: path)
  IO.println s!"{root} no path"
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := args.head!.toName}] {}
  for name in args.tail do
    traceChoice env name.toName


