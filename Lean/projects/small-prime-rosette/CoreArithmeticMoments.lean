import CoreArithmeticShard0
import CoreArithmeticShard1
import CoreArithmeticShard2
import CoreArithmeticShard3
import CoreArithmeticShard4
import CoreArithmeticShard5
import CoreArithmeticShard6
import CoreArithmeticShard7
import CoreArithmeticShard8

namespace Rosette.CoreArithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem fourthShards1000 : fourthShards (coeffs 1000) = (3507382,8172470) := by
  rw [coeffs1000_eq]
  unfold fourthShards
  have hr : List.range 61 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] := by decide +kernel
  rw [hr]
  simp only [List.map_cons,List.map_nil,residue0,residue1,residue2,residue3,residue4,residue5,residue6,residue7,residue8,residue9,residue10,residue11,residue12,residue13,residue14,residue15,residue16,residue17,residue18,residue19,residue20,residue21,residue22,residue23,residue24,residue25,residue26,residue27,residue28,residue29,residue30,residue31,residue32,residue33,residue34,residue35,residue36,residue37,residue38,residue39,residue40,residue41,residue42,residue43,residue44,residue45,residue46,residue47,residue48,residue49,residue50,residue51,residue52,residue53,residue54,residue55,residue56,residue57,residue58,residue59,residue60,List.foldl_cons,List.foldl_nil]
  decide +kernel

#print axioms fourthShards1000

end Rosette.CoreArithmetic

