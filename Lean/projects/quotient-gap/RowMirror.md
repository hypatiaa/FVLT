# Shared signs, the Lissajous diagonal and the missing estimate

[FVLT proof path](FVLTPath.md) · [Lean](RowMirror.lean) · [Nucleus replay](RowMirror.log) · [Pairing experiment](mirror130.py) · [Winding experiment](knots130.py)

## What the combined instrument sees

In the [combined instrument](../../../viewers_latest/combined-oracle.html) use the paired-frequency Lissajous view with the mirrored pens. The code in liftedViews and buildPenGeometry gives normalized coordinates
\(x=\cos(u-v),\ y=\cos(u+v)\). Here \(u=\pi t_1s\) and \(v=-\pi c t_2s/Q\) on the nonzero branches. The carrier branch c=0 uses its own copy as the mirror and lies on the diagonal for every carrier longitude. That is distinct from setting the carrier rate to zero.

For opposite branches, \(x-y=2\sin u\sin v\). On a positive finite Clifford leaf the second complex coordinates coincide at the same time just when \(\sin v=0\). Extra projected coincidences occur at \(\sin u=0\) with \(\sin v\ne0\). Even a continuously diagonal trace at zero carrier rate can hide separate lifted points.

## An arithmetic encoding by mirror torus knots

Given distinct original sites a<b, set \(g=\gcd(a,b), p=(a+b)/(2g), q=(b-a)/(2g)\). Both divided sites are odd. Hence p,q are integers and coprime since a common divisor divides both divided sites. Choose cleared winding rates \((p,\pm q)\) in the [Clifford lift](../../../viewers_latest/fourier_viewer_comb-hopf_v0_4_19.html). Each orbit is a torus knot, possibly an unknot. The two images meet on the same leaf. They are not disjoint link components.

With time normalized to \(0\le t<2\), use \(u=\pi pt,\ v=\pi qt\). Count times, including t=0 once. This hand count follows from two grids of sizes 2p and 2q intersecting exactly at 0 and 1.

* Lissajous diagonal times \(D=2p+2q-2\).
* Same-time lifted meetings \(M=2q\).
* Intersections of the two orbit images with independent times \(2pq\), the absolute winding determinant. This third count is not used in the decoder.

The quotient windings are p−q and p+q. The decoder is

\[
  4ab=g^2(D+2-2M)(D+2).
\]

Thus the strip bonus is exactly \(6n^2<g^2(D+2-2M)(D+2)\le8n^2\). Retain g, the two signed arithmetic weights, and the physical diagonal separately. Counts alone lose the common scale. This is a new encoding of given sites, not an estimate from knot type or a claim that the viewer measures the sites automatically.

At n=40 take a=47, b=55. In the combined instrument use Q=51, t₁=1, t₂=4, ρ=1 and c=±1. The primitive pair (51,±4) yields D=108, M=8 and 408 image intersections. It recovers 2,585, inside the strip. The signs are −1 and +1. These two orientations contribute −4 together.

The integer experiment enumerates both grids explicitly at n=40. At 40, 900 and 2000 it checks the algebraic counts against every product on respectively 36, 20,100 and 99,681 unordered off-diagonal pairs. Restoring the diagonal and doubling the unordered terms recovers 39, 254 and 252. The display has finite input ranges. Larger examples use arithmetic windings directly.

## One shared sign per endpoint response

Use the [PrimeBridge model](PrimeBridge.md) exactly as specified there. Let δ(k) be the indicator of a prime minus the dyadic density. For each cofactor r and eligible second site b, accumulate

\[
 e(r,b)=\sum_{ub=r,\ k\ {\rm eligible}}
     -\mu(u)K(rk)(2-[k=P(b)])\delta(k).
\]

The checked program verifies the response against a direct double enumeration through n=6400. As in PrimeBridge, the prime loop counts each original ordered term exactly once including ties. Write H(b)=Σᵣ e(r,b). The replacement error is Σ_b μ(b)H(b). This uses the shared-variable idea in [Mirror21](Mirror21.lean). Its earlier Walsh theorem does not itself prove the new estimate.

Sort the H values on each sign separately, padding the shorter side with distinct zero-response dummy labels before sorting. Pair entries at equal rank. Each physical b enters exactly one response pair. Neither a repeated cofactor occurrence nor a dummy is a new physical endpoint. This bounds a signed sum by algebra. It gives no matching of all underlying contacts. Flipping one frozen response sign is a diagnostic, not a new consistent Möbius assignment to all factors.

For paired lists X,Y, let \(T=\sum_i |X_i-Y_i|\). The uncross inequality proves that sorting minimizes this absolute cost by successive removal of inversions. It is also the exact worst signed total for arbitrary independent flips of the paired differences. The signed estimate may hold even if T grows faster than n.

The squared distance of a point (X,Y) from the Lissajous diagonal is \((X-Y)^2/2\). For these response points define \(J=\sum_i(X_i-Y_i)^2\). Then \(2T\le m+J\) for m pairs. This is a comparison of coordinates, not an identification of the arithmetic responses with cosines. A uniform J=O(n) would be sufficient since m≤n. It is stronger than necessary.

n | signed error/n | adjacent cost/n | sorted T/n | J/n
---|---:|---:|---:|---:
900 | −0.2314 | 0.7372 | 0.3721 | 1.79076
2000 | 0.0010 | 1.3465 | 0.4069 | 2.05002
6400 | 1.0501 | 2.5131 | 1.0818 | 13.02619
12800 | 0.8470 | 3.8676 | 0.8470 | 7.48140
25600 | 1.2022 | 4.9682 | 1.2082 | 16.06406

Adjacent cost uses a greedy left-to-right scan of opposite neighbors with unmatched entries at absolute cost. The experiment uses exact rational arithmetic before display rounding. At 12,800 the sorted bound equals the absolute signed error. This alone gives no independent saving. The sorting rule uses measured errors, so independent control of their distribution is essential.

**Proof boundary.** Lean proves the real projection identities, decoder given counts, finite sign exchange, disjoint label cardinality, conditional signed estimate, scalar squared-cost bound and final triangle inequality. The counting, loop identification and sorting argument are hand deductions with finite tests. A uniform signed model bound and either a uniform replacement budget or a different signed error estimate remain open. No principal window, RH, GRH or prior W estimate enters.
