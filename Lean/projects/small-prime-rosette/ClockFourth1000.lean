import ClockFourthCertified
import CoreArithmeticMoments

namespace RosetteSmallPrime.ClockFourth
open Rosette.CoreArithmetic RosetteTail

attribute [local irreducible] period

/-- Exact signed fourth moment of the 1000-cutoff fair small-prime clock. -/
theorem fair_fourth1000 :
    (∑ t : ZMod (period 1000), ‖clock (support 1000) (frequency 1000)
      (mertensCoefficient 1000) t‖^4) / period 1000 = (3507382 : ℝ) :=
  fair_fourth1000_of_shards fourthShards1000

/-- Exact fourth moment of the absolute-coefficient control on the same clock. -/
theorem fair_unsigned_fourth1000 :
    (∑ t : ZMod (period 1000), ‖clock (support 1000) (frequency 1000)
      (fun d => |mertensCoefficient 1000 d|) t‖^4) / period 1000 = (8172470 : ℝ) :=
  fair_unsigned_fourth1000_of_shards fourthShards1000

/-- The threshold is imposed on squared magnitude, with a strict inequality. -/
theorem cantelli1000 : tail intensity1000 5624 ≤ (1382169 : ℝ)/12720491 :=
  cantelli1000_of_shards fourthShards1000

#print axioms fair_mean1000
#print axioms fair_fourth1000
#print axioms fair_unsigned_fourth1000
#print axioms cantelli1000

end RosetteSmallPrime.ClockFourth
