# Pinned Lean build inputs

The Scout run used Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

- [Alpöge extraction, including the primitive-character large sieve](https://github.com/TomasOrtega/RH/tree/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean)
- [FVLT Crystal bridge and Perron modules for Lean 4.33.1](https://github.com/hypatiaa/FVLT/tree/8370e7a4e1fb87caf50404b767b7d9af6c3eec19/Lean/projects/farey-joint-433)
- [Principal automorphic window and Mertens proof](https://github.com/hypatiaa/FVLT/tree/deb26a3905cb970c061850d12080239f3b73f903/Lean/projects/square-root-cancellation/principal-window)
- [Composite Farey source modules](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/5bfbd9004e93aa4534526ac872b59533fd3716de/proof-atlas/evidence/farey-fvlt-20261204/farey)
- [Original FVLT Pólya–Vinogradov proof, before its Lean 4.33.1 port](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/5bfbd9004e93aa4534526ac872b59533fd3716de/proof-atlas/evidence/liu-tier-a-b/LIU_TIER_A_20261203/upstream/RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202/PartVIProp46_2_MeanSquare.lean)

Use the provided `port433/CompositeEnergy.lean` in the composite Farey
module directory for Lean 4.33.1. This port changes the simplification
lemma used for the reflected residue. The module statement is unchanged.
