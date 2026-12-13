import FVLT.BitArithmeticReduction
import FVLT.PowerGraph

/-! The power-of-two graph closes the arithmetization of Ackermann membership. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open FVLT.PrimeBoundary.Hierarchy.Arith
open FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph

/-- The power-of-two graph is arithmetical in the relational formula language. -/
theorem pow2Arithmetic : Pow2Arithmetic :=
  ⟨graphAt, graphAt_iff⟩

/-- Ackermann bit membership is arithmetical. -/
theorem bitArithmetic : BitArithmetic :=
  bitArithmetic_of_pow2 pow2Arithmetic

end FVLT.PrimeBoundary.Hierarchy.Constructible