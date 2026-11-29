import CoreArithmeticPartition

namespace Rosette.CoreArithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem residue7 : sumsIn (binsResidue table1000 7) = (50708,124180) := by decide +kernel
theorem residue8 : sumsIn (binsResidue table1000 8) = (50468,133636) := by decide +kernel
theorem residue9 : sumsIn (binsResidue table1000 9) = (57125,140141) := by decide +kernel
theorem residue10 : sumsIn (binsResidue table1000 10) = (69752,140744) := by decide +kernel
theorem residue11 : sumsIn (binsResidue table1000 11) = (55988,132772) := by decide +kernel
theorem residue12 : sumsIn (binsResidue table1000 12) = (57497,135609) := by decide +kernel
theorem residue13 : sumsIn (binsResidue table1000 13) = (56376,140488) := by decide +kernel

end Rosette.CoreArithmetic
