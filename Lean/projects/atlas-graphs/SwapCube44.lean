import LayerBalance
open PrimePairSwap LayerBalance
namespace SwapCube44

def residue (n : ℕ) : ℤ := if n = 1 then 1 else if n = 2 then -1 else 0
def chi : QuadChar where
  val n := residue (n % 3)
  map_one := rfl
  map_mul m n := by
    rw [Nat.mul_mod]
    exact (show ∀ i j : Fin 3, residue ((i.val*j.val)%3) = residue i.val * residue j.val by decide)
      ⟨m%3, Nat.mod_lt _ (by decide)⟩ ⟨n%3, Nat.mod_lt _ (by decide)⟩
  val_cases n := by unfold residue; split_ifs <;> simp
def a : ℕ × ℕ := (5,7)
def b : ℕ × ℕ := (11,13)
def c : ℕ × ℕ := (17,19)
theorem valid : ValidPairs chi [a,b,c] := by constructor <;> decide +kernel

abbrev Bits := Bool × Bool × Bool
def site (u : Bits) := (if u.1 then 7 else 5) * (if u.2.1 then 13 else 11) * (if u.2.2 then 19 else 17 : ℕ)
def flipA (u : Bits) : Bits := (!u.1,u.2)
def flipB (u : Bits) : Bits := (u.1,!u.2.1,u.2.2)
def flipC (u : Bits) : Bits := (u.1,u.2.1,!u.2.2)

theorem distinct : ∀ i j : Bits, site i = site j → i = j := by decide +kernel
theorem live : ∀ u : Bits, isLive chi (site u) ∧ 1729/2 < site u ∧ site u ≤ 1729 := by
  decide +kernel
theorem cube : ∀ u : Bits,
    swapMap [a] 1729 (site u) = some (site (flipA u)) ∧
    swapMap [b] 1729 (site u) = some (site (flipB u)) ∧
    swapMap [c] 1729 (site u) = some (site (flipC u)) := by decide +kernel

def run (X : ℕ) (n : ℕ) (ps : List (ℕ × ℕ)) :=
  ps.foldl (fun t p => t.bind (swapMap [p] X)) (some n)
theorem allOrders : ∀ u : Bits, ∀ ps ∈ [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]],
    run 1729 (site u) ps = some (site (!u.1,!u.2.1,!u.2.2)) := by decide +kernel
theorem priority : swapMap [a,b,c] 1729 935 = some 1309 ∧
    swapMap [b,a,c] 1729 935 = some 1105 := by decide +kernel
theorem clipped : isLive chi 77 ∧ isLive chi 65 ∧
    run 80 77 [a,b] = some 65 ∧ run 80 77 [b,a] = none ∧
    run 100 77 [a,b] = some 65 ∧ run 100 77 [b,a] = some 65 := by decide +kernel
#print axioms valid
#print axioms live
#print axioms cube
#print axioms allOrders
#print axioms priority
#print axioms clipped
end SwapCube44
