import CoreArithmeticPartition

namespace Rosette.CoreArithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem residue35 : sumsIn (binsResidue table1000 35) = (62780,132428) := by decide +kernel
theorem residue36 : sumsIn (binsResidue table1000 36) = (62562,140978) := by decide +kernel
theorem residue37 : sumsIn (binsResidue table1000 37) = (61268,133364) := by decide +kernel
theorem residue38 : sumsIn (binsResidue table1000 38) = (64932,141924) := by decide +kernel
theorem residue39 : sumsIn (binsResidue table1000 39) = (63300,137436) := by decide +kernel
theorem residue40 : sumsIn (binsResidue table1000 40) = (64716,140444) := by decide +kernel
theorem residue41 : sumsIn (binsResidue table1000 41) = (48842,135842) := by decide +kernel

end Rosette.CoreArithmetic
