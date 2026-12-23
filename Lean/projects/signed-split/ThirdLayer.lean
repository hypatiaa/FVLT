import ParityLayers
namespace Garcia.Layers
open DivRows
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
def support443 := (List.range 444).filter fun e => mu e != 0
theorem uniqueTop :
    443^2 ≤ 3*65417 ∧ 3*65417 < 444^2 ∧
    (support443.filter fun e => omegaCount e ≥ 3) = [385] ∧
    omegaCount 385 = 3 := by decide +kernel
-- Unique possible newest endpoint 385 is 1 mod 6.
def row443 (d : Nat) : Int × Int :=
  let q := fun e => K ((6*65417/(d*e))%72)
  let es := support443.filter fun e => d < e && 443 < d*e && q e != 0
  if !(es.contains 385) then ((0:Int),(0:Int)) else
  let mid := es.length/2
  let half := fun e => if (es.filter (· < e)).length < mid then (1:Int) else -1
  let w := mu 385 * half 385 * ((q 385).natAbs:Int)
  (es.zipIdx.foldl (fun (s,c) (f,i) =>
    if f%6 = 5 ∧ orbit (f%13) ≠ orbit (385%13) ∧ q f*q 385 < 0 then
      let z := w * mu f * (if i < mid then 1 else -1) * ((q f).natAbs:Int)
      if Nat.gcd 385 f > 1 then (s+z,c) else (s,c+z)
    else (s,c)) ((0:Int),(0:Int)))
def totals443 := support443.foldl (fun (s,c) d =>
  let z := row443 d
  (s+z.1,c+z.2)) ((0:Int),(0:Int))
#eval totals443
theorem third : totals443 = (1886,-3839) := by decide +kernel
#print axioms uniqueTop
#print axioms third
end Garcia.Layers
