import FVLT.OrdinalGraph
import FVLT.OrdinalGraphIndependent
import FVLT.BitArithmeticClosed

/-! Semantic crosscheck of the Scout graph and the independent finite-sum bridge.
Both developments use FVLT.PowerGraph. No identification of Formula expressions is needed. -/
namespace FVLT.PrimeBoundary.Hierarchy.Crosscheck

open Arith

theorem independent_on_scout_code (i j : ℕ) (v : ℕ → ℕ) :
    holds (OrdinalGraphIndependent.ordGraphAt i j) v ↔
      v j = Constructible.ordinalCode (v i) :=
  OrdinalGraphIndependent.ordGraphAt_iff_of_sum
    Constructible.ordinalCode Constructible.ordinalCode_eq_sum i j v

theorem graph_agreement (i j : ℕ) (v : ℕ → ℕ) :
    holds (Constructible.ordGraphAt i j) v ↔
      holds (OrdinalGraphIndependent.ordGraphAt i j) v :=
  (Constructible.ordGraphAt_iff i j v).trans (independent_on_scout_code i j v).symm

theorem order_from_independent_graph {i j k l : ℕ} {v : ℕ → ℕ}
    (h₁ : holds (OrdinalGraphIndependent.ordGraphAt i j) v)
    (h₂ : holds (OrdinalGraphIndependent.ordGraphAt k l) v) :
    Constructible.hfMem (v j) (v l) ↔ v i < v k := by
  rw [(independent_on_scout_code i j v).mp h₁, (independent_on_scout_code k l v).mp h₂]
  exact Constructible.hfMem_ordinalCode_iff

#print axioms independent_on_scout_code
#print axioms graph_agreement
#print axioms order_from_independent_graph
#print axioms Constructible.ordinalGraphArithmetic
#print axioms Constructible.hfMem_ordinalCode_iff
#print axioms OrdinalGraphIndependent.ordGraphAt_iff_of_sum

end FVLT.PrimeBoundary.Hierarchy.Crosscheck
