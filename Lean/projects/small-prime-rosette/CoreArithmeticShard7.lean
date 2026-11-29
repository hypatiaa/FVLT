import CoreArithmeticPartition

namespace Rosette.CoreArithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem residue49 : sumsIn (binsResidue table1000 49) = (56685,136445) := by decide +kernel
theorem residue50 : sumsIn (binsResidue table1000 50) = (64328,136504) := by decide +kernel
theorem residue51 : sumsIn (binsResidue table1000 51) = (60116,133268) := by decide +kernel
theorem residue52 : sumsIn (binsResidue table1000 52) = (58807,138943) := by decide +kernel
theorem residue53 : sumsIn (binsResidue table1000 53) = (50852,132868) := by decide +kernel
theorem residue54 : sumsIn (binsResidue table1000 54) = (56484,134612) := by decide +kernel
theorem residue55 : sumsIn (binsResidue table1000 55) = (61296,140464) := by decide +kernel

end Rosette.CoreArithmetic
