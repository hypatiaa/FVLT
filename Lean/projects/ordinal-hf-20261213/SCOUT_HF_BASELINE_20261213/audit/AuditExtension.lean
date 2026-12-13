import FVLT.DiagonalClassification
import FVLT.ConstructibleInitial
import FVLT.BitArithmeticReduction
import FVLT.PowerGraph
import FVLT.BitArithmeticClosed
import FVLT.OrdinalCodes
import FVLT.OrdinalGraph

set_option pp.oneline true

#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.mem_meaning_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.mem_anti_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.isSetAlgebra_symmDiff_mem
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.mem_total_of_finite_symmDiff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.infinite_disagreement
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.exists_formula_surjection
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.avoid_succ
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.pick_mem
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.pick_not_mem_avoid
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.avoid_mono
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.pick_injective
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.exists_surjective_anti_eq
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.anti_surjective_image
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.hfMem_iff_testBit
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.hfMem_lt
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.hf_ext
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.hfMem_irrefl
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.hfMem_wf
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.hfMem_zero
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.holds_conjunction
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.holds_bindConst
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.testBit_true_iff_div
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.testBit_true_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.holds_some_conj
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.holds_ltF
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.holds_oddF
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.holds_bitFormula
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.bitArithmetic_of_pow2
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.both_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.all_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.impl_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.rem_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.read_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.seq_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.cell_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.ends_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.inc_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.steps_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.graph_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.power_graph_exists
#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph.graphAt_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.pow2Arithmetic
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.bitArithmetic
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ordinalCode_eq_sum
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ordinalCode_lt_succ
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ordinalCode_strictMono
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ordinalCode_injective
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.equivBitIndices_ordinalCode
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.hfMem_ordinalCode
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.hfMem_ordinalCode_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ord_seq_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ordEnds_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ordInc_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ordSteps_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ordGraph_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ordGraphAt_iff
#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.ordinalGraphArithmetic