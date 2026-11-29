import CoreArithmetic1000
import Std.Data.TreeMap.Lemmas

namespace Rosette.CoreArithmetic
abbrev BinMap := Std.TreeMap ℕ (ℤ × ℤ)
abbrev Entry := ℕ × ℤ

def getBin (t : BinMap) (n : ℕ) : ℤ × ℤ := t[n]?.getD (0,0)

def addBin (t : BinMap) (n : ℕ) (a : ℤ) : BinMap :=
  let b := getBin t n
  t.insert n (b.1+a,b.2+|a|)

def addRow (x : Entry) (t : BinMap) (ys : List Entry) : BinMap :=
  ys.foldl (fun acc y => addBin acc (x.1*y.1) (x.2*y.2)) t

def bins (c : List Entry) : BinMap := c.foldl (fun acc x => addRow x acc c) {}

def bucketMoments (c : List Entry) : ℤ × ℤ :=
  (bins c).toList.foldl (fun acc row =>
    (acc.1+row.2.1^2,acc.2+row.2.2^2)) (0,0)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The 61-way partition is for kernel evaluation only.  For every nonzero
residue a modulo the prime 61, a^59 is its inverse. -/
def inverseIndex (d r : ℕ) : ℕ := ((d%61)^59*r)%61

def columnTable (c : List Entry) : List (List Entry) :=
  (List.range 61).map (fun r => c.filter fun x => x.1%61 == r)

def binsResidue (c : List Entry) (r : ℕ) : BinMap :=
  let groups := columnTable c
  c.foldl (fun t x => addRow x t (groups[inverseIndex x.1 r]?.getD [])) {}

def sumsIn (t : BinMap) : ℤ × ℤ :=
  t.toList.foldl (fun acc row => (acc.1+row.2.1^2,acc.2+row.2.2^2)) (0,0)

theorem table1000_invertible : ∀ x ∈ table1000, x.1%61 ≠ 0 := by decide +kernel

def fourthShards (c : List Entry) : ℤ × ℤ :=
  ((List.range 61).map (fun r => sumsIn (binsResidue c r))).foldl
    (fun acc z => (acc.1+z.1,acc.2+z.2)) (0,0)

end Rosette.CoreArithmetic
