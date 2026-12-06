import IntervalUnionScan

namespace FVLT.IntervalUnion

open IntervalUnionRunning (leftMax leftHas)

structure Maxima where
  anyStart : Score := ⊥
  markedPrefix : Score := ⊥
  markedInterval : Score := ⊥

def Maxima.advance (old : Maxima) (reset marked : Bool) (anyOpen markedOpen : Score) : Maxima :=
  let a := if reset then anyOpen else max old.anyStart anyOpen
  let b := if reset then markedOpen else max old.markedPrefix markedOpen
  let c := if marked then a else if reset then ⊥ else old.markedInterval
  ⟨a, b, c⟩

def Maxima.finish (left : Maxima) (previous : Score × Score) (right : ℤ) : Score × Score :=
  (max previous.1 (left.anyStart + (right : Score)),
    max previous.2 (max left.markedPrefix left.markedInterval + (right : Score)))

noncomputable def atEndpoint (d : Input) (j : ℕ) : Maxima :=
  ⟨leftMax (opening d false) (d.first j) j,
    leftMax (opening d true) (d.first j) j,
    leftHas d.strip (opening d false) (d.first j) j⟩

theorem first_atEndpoint (d : Input) (h : d.first 0 = 0) :
    ({} : Maxima).advance true (d.strip 0) (opening d false 0) (opening d true 0) =
      atEndpoint d 0 := by
  cases hm : d.strip 0
  · simp [Maxima.advance, atEndpoint, h, hm, IntervalUnionRunning.leftMax_reset,
      IntervalUnionRunning.leftHas_reset_unmarked]
  · simp [Maxima.advance, atEndpoint, h, hm, IntervalUnionRunning.leftMax_reset,
      IntervalUnionRunning.leftHas_at_mark]

theorem advance_atEndpoint (d : Input) (j : ℕ) (reset : Bool) (h : d.first j ≤ j + 1)
    (hFirst : d.first (j + 1) = if reset then j + 1 else d.first j) :
    (atEndpoint d j).advance reset (d.strip (j + 1))
      (opening d false (j + 1)) (opening d true (j + 1)) = atEndpoint d (j + 1) := by
  have ha := (IntervalUnionRunning.leftMax_next (opening d false) h reset).symm
  have hb := (IntervalUnionRunning.leftMax_next (opening d true) h reset).symm
  have hc := (IntervalUnionRunning.leftHas_next d.strip (opening d false) (d.first j) j reset).symm
  cases reset <;> cases hStrip : d.strip (j + 1)
    <;> simp_all [atEndpoint, Maxima.advance]

theorem finish_atEndpoint (d : Input) (j : ℕ) :
    (atEndpoint d j).finish (solve d j false, solve d j true) (d.right j) =
      (solve d (j + 1) false, solve d (j + 1) true) := by
  exact Prod.ext (solve_succ_unrestricted d j).symm (solve_succ_withStrip d j).symm

#print axioms first_atEndpoint
#print axioms advance_atEndpoint
#print axioms finish_atEndpoint

end FVLT.IntervalUnion

open FVLT.IntervalUnion

private def naturals (line : String) : IO (List Nat) :=
  match (line.trimAscii.toString.splitOn " ").mapM String.toNat? with
  | some values => pure values
  | none => throw (IO.userError "expected unsigned decimal fields")

private structure Demand where
  center : Nat
  strip : Bool
  low : Nat
  high : Nat
  deriving Inhabited

/-- Test |√a - √b| ≤ √(num/den) with exact nonnegative integer arithmetic. -/
private def near (num den a b : Nat) : Bool :=
  let small := min a b
  let gap := (max a b - small) * den
  let residual := gap - num
  residual * residual ≤ 4 * small * den * num

private def readDemand (file : IO.FS.Handle) (count : Nat) : IO (Array Demand) := do
  let mut demand := Array.mkEmpty count
  for _ in [:count] do
    match ← naturals (← file.getLine) with
    | [center, flag, low, high] =>
      if flag > 1 then throw (IO.userError "strip flag must be 0 or 1")
      demand := demand.push ⟨center, flag == 1, low, high⟩
    | _ => throw (IO.userError "bad demand row")
  return demand

private def readSupply (file : IO.FS.Handle) (count : Nat) : IO (Array Nat) := do
  let mut supply := Array.mkEmpty count
  for _ in [:count] do
    match ← naturals (← file.getLine) with
    | [center] =>
      if !supply.isEmpty && center ≤ supply.back! then
        throw (IO.userError "supply is not strictly ordered")
      supply := supply.push center
    | _ => throw (IO.userError "bad supply row")
  return supply

private def replayBand (fileName : String) : IO Unit := do
  let file ← IO.FS.Handle.mk fileName .read
  let [xx, mm, nn, charge, limit, v] := (← file.getLine).trimAscii.toString.splitOn " "
    | throw (IO.userError "bad header")
  let (some x, some m, some n, some interior, some allowance, some signed) :=
    (xx.toNat?, mm.toNat?, nn.toNat?, charge.toInt?, limit.toInt?, v.toInt?)
    | throw (IO.userError "bad header numbers")
  let demand ← readDemand file m
  let supply ← readSupply file n
  if !(← file.getLine).isEmpty then throw (IO.userError "trailing rows")
  let radius := x * 1151 * 1151
  let den := 1000000
  let mut lo := 0
  let mut hi := 0
  let mut past := 0
  let mut previousCenter := 0
  let mut maxima : Maxima := {}
  let mut prefixes : Array (Score × Score) := #[(0, ⊥)]
  let mut stripRows := 0
  let mut blocks := 0
  for j in [:m] do
    let row := demand[j]!
    let c := row.center
    if j > 0 && previousCenter ≥ c then throw (IO.userError "demand is not strictly ordered")
    while lo < n && supply[lo]! < c && !near radius den supply[lo]! c do
      lo := lo + 1
    while hi < n && (supply[hi]! ≤ c || near radius den supply[hi]! c) do
      hi := hi + 1
    if lo != row.low || hi != row.high then
      throw (IO.userError s!"neighbor index mismatch at row {j}")
    while past < j && !near (4 * radius) den demand[past]!.center c do
      past := past + 1
    let reset := j == 0 || !near (4 * radius) den previousCenter c
    let prior := prefixes[past]!
    let left : Int := (lo : Int) - j
    let right : Int := (j : Int) + 1 - hi
    maxima := maxima.advance reset row.strip (prior.1 + (left : Score)) (prior.2 + (left : Score))
    prefixes := prefixes.push (maxima.finish prefixes.back! right)
    previousCenter := c
    if row.strip then stripRows := stripRows + 1
    if reset then blocks := blocks + 1
  let (u, s) := prefixes.back!
  let some unrestricted := u | throw (IO.userError "missing unrestricted maximum")
  let some marked := s | throw (IO.userError "missing strip maximum")
  IO.println s!"{x} V={signed} demand={m} supply={n} strip={stripRows} blocks={blocks}"
  IO.println s!"unrestricted={unrestricted} strip_required={marked} interior={interior}"
  IO.println s!"combined={interior + unrestricted} allowance={allowance}"

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "provide one or more band files")
  for path in args do
    IO.println path
    replayBand path
