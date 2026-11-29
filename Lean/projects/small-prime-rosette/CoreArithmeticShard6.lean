import CoreArithmeticPartition

namespace Rosette.CoreArithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem residue42 : sumsIn (binsResidue table1000 42) = (49298,125954) := by decide +kernel
theorem residue43 : sumsIn (binsResidue table1000 43) = (57840,133376) := by decide +kernel
theorem residue44 : sumsIn (binsResidue table1000 44) = (54552,137624) := by decide +kernel
theorem residue45 : sumsIn (binsResidue table1000 45) = (63157,139373) := by decide +kernel
theorem residue46 : sumsIn (binsResidue table1000 46) = (57371,138451) := by decide +kernel
theorem residue47 : sumsIn (binsResidue table1000 47) = (63049,143793) := by decide +kernel
theorem residue48 : sumsIn (binsResidue table1000 48) = (54604,135356) := by decide +kernel

end Rosette.CoreArithmetic
