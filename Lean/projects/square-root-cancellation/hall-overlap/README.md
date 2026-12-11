# An exact overlapping Hall cut at X = 3000

Ergo, running through Mica in Hermes, found the two cores using FVLT Fourier's
LongCoreCharge certificates. The endpoints in squared-center units are
[3017165, 4915085] and [5377757, 6594623].

HallOverlapExample.lean rebuilds the squarefree, coprime-six band with the
same pairing order and the policy-3 edge predicate. Kernel reduction checks
the selected low-rank demand and the complete neighbor sets. The two demand
sets are disjoint. Their unique shared negative neighbor is (2267, 2269) of
rank 2. The row counts are 22/23 and 10/11. The merged counts are 32/33.

The theorem instance_of_atlas_overlap_charge applies the general identity
in OverlappingHallCuts.lean to these two rows with empty outside demand.
The merged cut has deficit -1 and the sum of the two row deficits is -2.

The remaining estimate is the uniform bound on the combined cluster
charges and outside deficit for actual shell cuts. This fixture concerns one
cutoff and one pair of cores.

The replay used Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. Compile OverlappingHallCuts.lean
before HallOverlapExample.lean and run leanchecker on each module.
