import Mathlib
open ArithmeticFunction
namespace Mix
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def value : ℕ → ℕ → ℤ
  | 0, _ => 1
  | d+1, n =>
    if n = 1 then 1 else
    let p := n.minFac
    if n / p % p = 0 then 0 else -value d (n / p)

def entry (k : ℕ) : ℤ × ℤ × ℤ :=
  let a := 4097 + 8*k
  let b := a + 6
  if a%3 = 0 then (0,0,0) else
  let s := value 14 a * value 14 b
  if a.minFac = a then
    if b.minFac = b then (s,0,0) else (0,s,0)
  else if b.minFac = b then (0,s,0) else (0,0,s)

def tally : ℕ → ℤ × ℤ × ℤ
  | 0 => (0,0,0)
  | n+1 => tally n + entry n

theorem result : tally 512 = (38,-69,38) := by decide +kernel
#print axioms result
end Mix
