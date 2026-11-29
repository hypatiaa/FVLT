import CoreArithmeticPartition

namespace Rosette.CoreArithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem residue56 : sumsIn (binsResidue table1000 56) = (58533,138469) := by decide +kernel
theorem residue57 : sumsIn (binsResidue table1000 57) = (66383,134991) := by decide +kernel
theorem residue58 : sumsIn (binsResidue table1000 58) = (55825,131433) := by decide +kernel
theorem residue59 : sumsIn (binsResidue table1000 59) = (56676,137700) := by decide +kernel
theorem residue60 : sumsIn (binsResidue table1000 60) = (57781,143981) := by decide +kernel

end Rosette.CoreArithmetic
