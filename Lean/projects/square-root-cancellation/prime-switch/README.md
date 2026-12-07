# Prime-switch endpoint packing and signed surplus

This package contains the Lean proof and finite calculations prepared by the
Vision seat. Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 replayed both modules on Scout.
[Replay log](SCOUT_LEAN_REPLAY.log) · [Public file hashes](SHA256SUMS.txt)

For ValidPairing, [the exact decomposition](EndpointSurplusBound.lean#L329)
is V = E + U + L. [Endpoint packing](EndpointSurplusBound.lean#L482)
gives |E| ≤ (3/2)√X at the integer ceiling threshold. The
[signed-surplus equivalence](EndpointSurplusBound.lean#L560) holds for every
cutoff schedule and every pairing family valid at that threshold for each
X ≥ 1. Lean also checks the [real/natural cutoff transfer](EndpointSurplusBound.lean#L606)
and the [equivalence with the square-shell mean](EndpointSurplusBound.lean#L804).

[Alpöge’s principal-window band theorem](https://github.com/hypatiaa/FVLT/blob/deb26a3905cb970c061850d12080239f3b73f903/Lean/projects/square-root-cancellation/principal-window/PrincipalBand.lean#L10-L18) supplies the analytic
bound through a mathematical application of the equivalence. That input was
checked separately on Lean 4.33.1. No RH or GRH hypothesis enters the
application. The independent Möbius-sign estimate for U + L remains open.

[The exact evidence rows](evidence.json) measure signed cancellation for
four cutoffs. At X = 73,791,943 and y = 97, U + L = −2,785
and |U| + |L| = 207,509. This tests the numerical cost of separating
the terms at that cutoff. The finite readings give no asymptotic bound or
obstruction.

Run **bash replay_scout.sh /path/to/pinned/library** with the documented
Mathlib tree and Lean 4.35.0 installed. Run **python surplus_probe.py** with
NumPy to regenerate the finite data. The public probe writes its results
next to the script.
