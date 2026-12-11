import Init

namespace FVLT.LongCoreCharge

structure Shell where
  q : Nat
  r : Nat
  rank : Nat
  deriving BEq, Repr

def Shell.product (shell : Shell) : Nat :=
  shell.q * shell.r

/-- Checks |sqrt(a) - sqrt(b)| ≤ sqrt(rn / rd) by integer arithmetic. -/
def near (rn rd a b : Nat) : Bool :=
  let lo := min a b
  let delta := (max a b - lo) * rd
  rd != 0 && (delta <= rn || (delta - rn)^2 <= 4 * lo * rd * rn)

def allowed (p n : Nat) : Bool :=
  p == n || (p == 4 && (n == 2 || n == 6)) ||
    (p == 8 && (n == 6 || n == 10)) || (p == 10 && n == 8)

def edge (rn rd : Nat) (p n : Shell) : Bool :=
  allowed p.rank n.rank && near rn rd p.product n.product

def noRepetition (shells : List Shell) : Bool :=
  let identities := shells.map fun shell => (shell.q, shell.r)
  identities.eraseDups.length == identities.length

def subset (selected pool : List Shell) : Bool :=
  selected.all fun shell => pool.contains shell

def neighborUnion (rn rd : Nat) (selected negatives : List Shell) : List Shell :=
  negatives.filter fun n => selected.any fun p => edge rn rd p n

def charge (selected neighbors : List Shell) : Int :=
  (selected.length : Int) - neighbors.length

structure HallWitness where
  selected : List Shell
  neighbors : List Shell
  claimedCharge : Int

def checkWitness (rn rd : Nat) (positives negatives : List Shell) (w : HallWitness) : Bool :=
  let computed := neighborUnion rn rd w.selected negatives
  noRepetition w.selected && noRepetition w.neighbors &&
    subset w.selected positives && subset computed w.neighbors && subset w.neighbors computed &&
    charge w.selected w.neighbors == w.claimedCharge

/-- A full finite identity check is relative to the supplied policy-3 vertex universes. -/
def checkFamily (rn rd : Nat) (positives negatives : List Shell)
    (witnesses : List HallWitness) : Bool :=
  rd != 0 && noRepetition (positives ++ negatives) &&
    noRepetition (witnesses.flatMap fun w => w.selected ++ w.neighbors) &&
    witnesses.all (checkWitness rn rd positives negatives)

/-- Check each cut against the same graph, then recompute the exact joint charge. -/
def checkJointCharge (rn rd : Nat) (positives negatives : List Shell)
    (witnesses : List HallWitness) (joint : Int) (selectedExcess neighborExcess : Nat) : Bool :=
  let selected := witnesses.flatMap HallWitness.selected
  let neighbors := witnesses.flatMap HallWitness.neighbors
  let selectedUnion := selected.eraseDups
  let neighborSet := neighbors.eraseDups
  rd != 0 && noRepetition (positives ++ negatives) &&
    witnesses.all (checkWitness rn rd positives negatives) &&
    charge selectedUnion neighborSet == joint &&
    selected.length - selectedUnion.length == selectedExcess &&
    neighbors.length - neighborSet.length == neighborExcess &&
    joint + (selectedExcess : Int) ==
      (witnesses.map HallWitness.claimedCharge).sum + (neighborExcess : Int)

def checkCoreAnchors (rn rd : Nat) (anchors : List Shell) : Bool :=
  anchors.length >= 2 && anchors.all (fun a => a.rank == 4) &&
    (anchors.zip (anchors.drop 1)).all (fun (a, b) =>
      a.product < b.product && near (4 * rn) rd a.product b.product)

def checkSeparated (rn rd : Nat) (cores : List (List Shell)) : Bool :=
  rd != 0 && cores.all (checkCoreAnchors rn rd) &&
    (cores.zip (cores.drop 1)).all (fun (first, second) =>
      match first.getLast?, second.head? with
      | some a, some b => a.product < b.product && !near (16 * rn) rd a.product b.product
      | _, _ => false)

structure HighWitness where
  demand : List Shell
  supply : List Shell
  ranks : List Nat
  matching : List (Shell × Shell)
  hall : HallWitness

/-- The matching and the attained Hall charge agree on the optimum's deficit. -/
def checkHigh (rn rd : Nat) (w : HighWitness) : Bool :=
  let matchedDemand := w.matching.map Prod.fst
  let matchedSupply := w.matching.map Prod.snd
  (w.ranks == [8, 10] || w.ranks == [12] || w.ranks == [14]) &&
    w.demand.all (fun p => w.ranks.contains p.rank) &&
    w.supply.all (fun n => w.ranks.contains n.rank) &&
    noRepetition (w.demand ++ w.supply) &&
    noRepetition (matchedDemand ++ matchedSupply) &&
    subset matchedDemand w.demand && subset matchedSupply w.supply &&
    w.matching.all (fun (p, n) => edge rn rd p n) &&
    checkWitness rn rd w.demand w.supply w.hall &&
    (w.demand.length : Int) - w.matching.length == w.hall.claimedCharge

structure LedgerRow where
  signedCore : Int
  halo : Nat
  highInside : Nat
  highMatched : Nat
  leftCollar : Nat
  rightCollar : Nat
  lowPositives : Nat
  lowNeighbors : Nat
  highPositives : Nat
  claimed : Int

def LedgerRow.computed (row : LedgerRow) : Int :=
  row.signedCore - row.halo + row.highInside - row.highMatched +
    row.leftCollar + row.rightCollar

def checkLedger (rows : List LedgerRow) (total : Int) : Bool :=
  rows.all (fun r => r.computed == r.claimed && r.highMatched <= r.highPositives &&
    ((r.lowPositives : Int) - r.lowNeighbors + r.highPositives - r.highMatched +
      r.leftCollar + r.rightCollar) == r.claimed) &&
    (rows.map LedgerRow.computed).sum == total

def tightLedger : List LedgerRow :=
  [⟨1432, 675, 14676, 14693, 0, 5, 418671, 419896, 16658, 745⟩,
   ⟨1812, 1386, 5957, 6003, 13, 2, 167838, 168405, 6950, 395⟩,
   ⟨3186, 1274, 78318, 78348, 4, 3, 1972150, 1979957, 88037, 1889⟩]

theorem tight_saved_ledger : checkLedger tightLedger 3029 = true := by decide
theorem tight_full_graph_value_rejected : checkLedger tightLedger 3031 = false := by decide

private def exampleP : List Shell :=
  [⟨1205, 1207, 4⟩, ⟨1243, 1247, 4⟩, ⟨1267, 1271, 4⟩, ⟨1333, 1337, 4⟩,
   ⟨1339, 1343, 4⟩, ⟨1345, 1349, 4⟩, ⟨1351, 1355, 4⟩]

private def exampleN : List Shell :=
  [⟨1223, 1229, 2⟩, ⟨1231, 1235, 4⟩, ⟨1279, 1283, 2⟩, ⟨1291, 1295, 4⟩,
   ⟨1297, 1301, 2⟩, ⟨1303, 1307, 2⟩, ⟨1321, 1327, 2⟩]

/-- The list includes an admissible-rank shell outside the actual neighbor union. -/
private def examplePool : List Shell := exampleN ++ [⟨1427, 1429, 2⟩]

theorem shell_fixture : checkFamily 2649602000 1000000 exampleP examplePool
    [⟨exampleP, exampleN, 0⟩] = true := by decide

theorem missing_neighbor_rejected : checkFamily 2649602000 1000000 exampleP examplePool
    [⟨exampleP, exampleN.tail, 1⟩] = false := by decide

theorem overlapping_family_rejected : checkFamily 2649602000 1000000 exampleP examplePool
    [⟨exampleP, exampleN, 0⟩, ⟨exampleP, exampleN, 0⟩] = false := by decide

theorem distant_neighbor_rejected : checkFamily 2649602000 1000000 exampleP examplePool
    [⟨exampleP, examplePool, -1⟩] = false := by decide

private def pEight : Shell := ⟨10, 10, 8⟩
private def pTen : Shell := ⟨11, 11, 10⟩
private def nTen : Shell := ⟨10, 11, 10⟩

theorem high_dual_fixture : checkHigh 1 1
    ⟨[pEight, pTen], [nTen], [8, 10], [(pEight, nTen)], ⟨[pEight, pTen], [nTen], 1⟩⟩ =
    true := by decide

end FVLT.LongCoreCharge
