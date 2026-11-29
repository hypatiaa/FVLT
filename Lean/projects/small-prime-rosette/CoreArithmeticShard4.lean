import CoreArithmeticPartition

namespace Rosette.CoreArithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem residue28 : sumsIn (binsResidue table1000 28) = (54648,133384) := by decide +kernel
theorem residue29 : sumsIn (binsResidue table1000 29) = (50656,130112) := by decide +kernel
theorem residue30 : sumsIn (binsResidue table1000 30) = (62208,132208) := by decide +kernel
theorem residue31 : sumsIn (binsResidue table1000 31) = (60356,131060) := by decide +kernel
theorem residue32 : sumsIn (binsResidue table1000 32) = (58836,145060) := by decide +kernel
theorem residue33 : sumsIn (binsResidue table1000 33) = (57852,134620) := by decide +kernel
theorem residue34 : sumsIn (binsResidue table1000 34) = (64455,141215) := by decide +kernel

end Rosette.CoreArithmetic
