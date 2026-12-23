import HeightBand
open DirectTail Reflected LiftVernier
namespace Collision61
def slowEntries (x : Nat) :=
  (ds x).flatMap fun d =>
    (((ds x).filter (eligible x d)).filter (fun e => 6*x/(d*e) < e)).map fun e =>
      (d,e,6*x/(d*e),foldQ x d e)
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem entries : hgt 61 = 13 ∧ slowEntries 61 =
    [(5,11,6,6),(5,13,5,5),(7,11,4,4),(7,13,4,4),(11,13,2,2)] := by decide +kernel
def count (d i k : Nat) :=
  ((slowEntries 61).filter fun (a,_,n,j) => a=d && j=i && n/72=k).length
theorem excess :
    count 5 6 0 ^ 2 + count 5 5 0 ^ 2 + count 7 4 0 ^ 2 + count 11 2 0 ^ 2 = 7 ∧
    (slowEntries 61).length = 5 := by decide +kernel
#print axioms entries
#print axioms excess
end Collision61
