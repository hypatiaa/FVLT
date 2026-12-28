import D52Combined
open Finset CommonFibre50 ArithmeticFunction
namespace Count53
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def pool (z : ℤ) := (Ioc 1327 2654).filter fun n => n.Coprime 6 ∧ moebius n = z
theorem plus : (pool 1).card = 201 := by decide +kernel
theorem minus : (pool (-1)).card = 200 := by decide +kernel
#print axioms plus
#print axioms minus
end Count53
