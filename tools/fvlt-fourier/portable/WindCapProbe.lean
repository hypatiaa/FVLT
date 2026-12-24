import WindCap
namespace Fidelity
open WindCap
theorem cutoffWitness : 11 ∈ supp 62 7 ∧ 13 ∈ supp 62 7 ∧
    11 ∉ (supp 62 7).filter (fun e => e ∣ 62) ∧
    13 ∉ (supp 62 7).filter (fun e => e ∣ 62) := by
  simp only [supp, Finset.mem_filter, ht]
  decide +kernel
#print axioms cutoffWitness
end Fidelity
