import Survivor900
namespace SurvivorMix900
open Survivor900 Blind900
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def combined (x : ℕ) : Vec :=
  List.zipWith (· + ·) (col x (36,75)) (col x (9,300))

theorem shared_direction :
    combined 5133 = [5,1,-4,31,3] ∧ combined 5133 = combined 21333 ∧
    cert c5133 (combined 5133) = true ∧ cert c21333 (combined 21333) = true := by
  decide +kernel
end SurvivorMix900
