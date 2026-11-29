import CoreArithmeticPartition

namespace Rosette.CoreArithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem residue14 : sumsIn (binsResidue table1000 14) = (65655,139311) := by decide +kernel
theorem residue15 : sumsIn (binsResidue table1000 15) = (57610,140762) := by decide +kernel
theorem residue16 : sumsIn (binsResidue table1000 16) = (60248,135992) := by decide +kernel
theorem residue17 : sumsIn (binsResidue table1000 17) = (48736,130368) := by decide +kernel
theorem residue18 : sumsIn (binsResidue table1000 18) = (54928,135296) := by decide +kernel
theorem residue19 : sumsIn (binsResidue table1000 19) = (50841,137881) := by decide +kernel
theorem residue20 : sumsIn (binsResidue table1000 20) = (55937,138945) := by decide +kernel

end Rosette.CoreArithmetic
