import CoreArithmeticPartition

namespace Rosette.CoreArithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem residue21 : sumsIn (binsResidue table1000 21) = (63596,132492) := by decide +kernel
theorem residue22 : sumsIn (binsResidue table1000 22) = (59349,135725) := by decide +kernel
theorem residue23 : sumsIn (binsResidue table1000 23) = (63040,132688) := by decide +kernel
theorem residue24 : sumsIn (binsResidue table1000 24) = (60392,134840) := by decide +kernel
theorem residue25 : sumsIn (binsResidue table1000 25) = (54521,135649) := by decide +kernel
theorem residue26 : sumsIn (binsResidue table1000 26) = (60304,135680) := by decide +kernel
theorem residue27 : sumsIn (binsResidue table1000 27) = (62778,139282) := by decide +kernel

end Rosette.CoreArithmetic
