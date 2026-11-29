import CoreArithmeticPartition

namespace Rosette.CoreArithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem residue0 : sumsIn (binsResidue table1000 0) = (0,0) := by decide +kernel
theorem residue1 : sumsIn (binsResidue table1000 1) = (61704,138032) := by decide +kernel
theorem residue2 : sumsIn (binsResidue table1000 2) = (52112,132448) := by decide +kernel
theorem residue3 : sumsIn (binsResidue table1000 3) = (58453,134653) := by decide +kernel
theorem residue4 : sumsIn (binsResidue table1000 4) = (64089,139225) := by decide +kernel
theorem residue5 : sumsIn (binsResidue table1000 5) = (57171,136819) := by decide +kernel
theorem residue6 : sumsIn (binsResidue table1000 6) = (56956,135132) := by decide +kernel

end Rosette.CoreArithmetic
