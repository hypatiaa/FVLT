# Graphs in The Arithmetic Atlas

## Quotients and divisor products

[Hub42](Hub42.lean) shows that an edge either stays in its class or witnesses a directed crossing between two different classes. A sequence of such crossings may have incompatible representatives in the intermediate classes. The second theorem proves connectivity after a single deletion in a product with a spare coordinate in each connected factor. [Replay](Hub42.log)

[HubQuotientSeparation](HubQuotientSeparation.lean) treats undirected graphs. The Cartesian product of two connected graphs with at least two vertices each has no cut vertex, no leaf and a four-cycle through each edge. If the factors have coprime moduli greater than one, multiplication identifies their divisor graphs with the divisor graph of the product. The examples include 720, 1001 and 720720. [Dependence on axioms](HubQuotientSeparation.log) · [Kernel replay](replay42.log)

These are necessary tests for a product. A four-cycle in an undirected graph alone supplies neither a directed diamond nor equality between composed maps. An editorial reading path has a different meaning from a constant reference in a Lean declaration. The theorems do not certify the extraction of the atlas graph or imply independent cancellation.

## Reproduction

Use Lean 4.35.0 with its matching Mathlib project. In this directory with the project environment active, put the working directory on LEAN_PATH and run the following commands.

~~~sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DwarningAsError=true -o Hub42.olean Hub42.lean && leanchecker Hub42
lean -DautoImplicit=false -DwarningAsError=true -o HubQuotientSeparation.olean HubQuotientSeparation.lean && leanchecker HubQuotientSeparation
~~~

## Directed squares

[Grid43](Grid43.lean) proves that unit coordinate increments commute. A path of two such increments between fixed endpoints has at most two distinct intermediate sites. The proof also checks an explicit eight-site graph. Removing its two shortcuts with two-step witnesses leaves exactly the directed covers of a 2 × 4 grid. [Replay](Grid43.log)

The rows of this snapshot run from left to right. Each column also has a step down.

| Row | 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| 0 | LayerBalance.layerOf | LayerBalance.layerSet | LayerBalance.Tlayer | PolyParity.Ppoly |
| 1 | LayerBalance.layerOf_le_self | LayerBalance.sum_liveSet_eq_sum_layers | LayerBalance.Vchi_eq_sum_layers | PolyParity.Ppoly_one |

The separate [finite audit](square43.log) uses [303 compiled declarations](extract42.log) and a [theorem-only pilot](direct41.log). The 1,045 direct references in the larger sample reduce to 495 edges after removing transitive shortcuts. Of these, 290 lie in at least one of 120 induced directed diamonds. The divisor cover graphs for 720, 1001 and 720720 have 38, 6 and 1,192 such diamonds, covering all their edges.

In the reduced graph, PrimePairSwap.QuadChar reaches PrimePairSwap.firstHit_swap_props in two steps through three different declarations in the same namespace, isLive, prime_swap_chi and term. This rules out an injective assignment sending every reduced edge to a single unit increment. It leaves other representations open. Neither the finite audit nor the checked eight-site table asserts equality of maps composed along two proof routes.

Reproduce the finite graph audit from this directory with Python and NetworkX using `python square43.py`. [Extract41](Extract41.lean) and [Extract42](Extract42.lean) document the selection of names and direct references. These inspection scripts require prebuilt imports including the [middle strip](../zero-free-atlas-bridge/middle/) modules and [dyadic thinning](../dyadic-thinning/). Use the middle strip version of Band for the primitive declarations. They are separate from the proof modules. Recheck Grid43 in the Lean environment described above.

~~~sh
lean -DwarningAsError=true -o Grid43.olean Grid43.lean && leanchecker Grid43
~~~

[CheckGrid43](CheckGrid43.lean) uses run_cmd after loading Grid43 and the same compiled modules as Extract42. Run `lean CheckGrid43.lean` with the middle strip modules ahead of dyadic thinning on LEAN_PATH. The [environment check](CheckGrid43.log) compares the entire eight-element interval, all 64 entries in the direct-reference table, and the six covers in the obstruction. This audit uses the loaded environment and is separate from the kernel theorem for the table.

## The divisor interval of 24

[Divisor24](Divisor24.lean) identifies the reduced eight-site graph with the directed prime covers of the divisors of 24. Reading the rows in the table above, the address of row i and column j is 3^i × 2^j.

| Row | 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| 0 | 1 | 2 | 4 | 8 |
| 1 | 3 | 6 | 12 | 24 |

The diagram displays the two rows as columns.

![Dependency covers and their prime multipliers](Divisor24.svg)

Every address divides both 720 and 720720. Since the edge test uses divisibility with a prime quotient, the same eight divisors induce this graph in each. The comparison is local. Reproduce the [kernel replay](Divisor24.log) after Grid43.

~~~sh
lean -DwarningAsError=true -o Divisor24.olean Divisor24.lean && leanchecker Divisor24
~~~

[Limit1001](Limit1001.lean) excludes even a noninjective map from the same eight-site graph to the divisors of 1001 that sends each reduced edge to an upward prime step. Four consecutive steps would multiply the starting divisor by at least 7⁴. The inequality uses orientation. Every undirected edge of the divisor graph of 1001 can still belong to a square. [Replay](Limit1001.log)

~~~sh
lean -DwarningAsError=true -o Limit1001.olean Limit1001.lean && leanchecker Limit1001
~~~

## Directed diamond tests

[DirectedDiamondProduct](DirectedDiamondProduct.lean) proves unique completion of two orthogonal outgoing edges in a directed Cartesian product. Every edge lies in an induced diamond if neither factor has an isolated vertex. For divisor graphs with two coprime factors greater than one, each directed edge lies in such a diamond and the two middle vertices of any diamond have a unique common successor. The specializations include 720, 1001 and 720720. [Axioms](DirectedDiamondProduct.log) · [Replay](replay43.log)

The abstract three-by-two product contains two neighboring diamonds. The raw declaration sample contains 147 induced diamonds, covering 274 of its 1,045 edges. Transitive reduction changes the edge set and exposes a larger two-by-four interval. These sample counts are separate from the abstract product theorem.

~~~sh
lean -DwarningAsError=true -o DirectedDiamondProduct.olean DirectedDiamondProduct.lean && leanchecker DirectedDiamondProduct
~~~

## The Boolean cube of 1001

[Boolean1001](Boolean1001.lean) assigns one bit each to 7, 11 and 13. The eight choices give the eight divisors bijectively. Divisibility corresponds to inclusion, and an upward prime step sets one previously unset bit. Fixing one of the three bits to either value gives the six square faces. This explains why the directed graph differs from the two-by-four interval despite having the same number of sites. [Replay](Boolean1001.log)

~~~sh
lean -DwarningAsError=true -o Boolean1001.olean Boolean1001.lean && leanchecker Boolean1001
~~~

![Three independent prime directions versus a repeated direction](CubeAndGrid43.svg)

## The prime exchange cube at 1729

[SwapCube44](SwapCube44.lean) uses three disjoint prime pairs (5, 7), (11, 13) and (17, 19), with the real character modulo three. Choosing one prime from each pair gives eight distinct live sites in the interval (1729/2, 1729]. A single specified exchange toggles the corresponding bit. Applying all three exchanges in any of the six orders reaches the opposite corner.

A priority list instead chooses the first eligible pair. From 935, starting with the first pair gives 1309 while starting with the second gives 1105. The band can obstruct even an explicit sequence of exchanges. From 77, just one of the two orders reaches 65 at cutoff 80. Both reach it at cutoff 100. These are finite results. [Replay](SwapCube44.log)

Build [PrimePairSwap](../zero-free-atlas-bridge/middle/PrimePairSwap.lean) and [LayerBalance](../zero-free-atlas-bridge/middle/LayerBalance.lean) and add their output directory to LEAN_PATH before running the next commands.

~~~sh
lean -DwarningAsError=true -o SwapCube44.olean SwapCube44.lean && leanchecker SwapCube44
~~~

## The exact window and layer weights

[SignedOrbit44](SignedOrbit44.lean) proves that all eight sites lie in the dyadic band exactly for 1729 ≤ X < 1870. Flipping the first bit reverses the signed term and preserves the prime occupation layer. Thus the eight terms sum to zero with any real weight depending only on that layer. This gives no estimate for sites outside this cube. The general halving identity retains a final prefix after k bands. [Replay](SignedOrbit44.log)

~~~sh
lean -DwarningAsError=true -o SignedOrbit44.olean SignedOrbit44.lean && leanchecker SignedOrbit44
~~~

## A square with one missing corner

[Corner44](Corner44.lean) implements a different response to blocked swaps from the optional-valued sequence in SwapCube44. The map invFun stays at the current site when the proposed swap is outside the window. Start at a retained site where the two uncut operations agree after applying both, and the two intermediate sites and common destination are pairwise distinct. The clipped orders disagree exactly when two of those three sites survive. [Replay](Corner44.log)

![Two prime swaps stop at different sites when the band excludes 12331](MissingCorner44.svg)

At 5369 with pairs (7, 11) and (13, 19), both uncut orders reach 12331. At cutoff 10000 the endpoint is missing. The clipped orders finish at 7847 and 8437. The [separate enumeration](corners44.py) considers the 1,267 squarefree entries coprime to 30 in (5000, 10000]. All 18 disagreements come from six distinct squares retaining three sites each. [Finite run](corners44.log)

~~~sh
lean -DwarningAsError=true -o Corner44.olean Corner44.lean && leanchecker Corner44
~~~

## Which operations do the two endpoints detect?

[Readout44](Readout44.lean) multiplies a function P(z) by (z²)^i. This commutes with reflection z ↦ −z and leaves both endpoint readings at 1 and −1 unchanged. For a fixed P with P(2) nonzero, evaluation at 2 distinguishes the exponents. Applied to the occupation polynomial, the endpoint pair records the signed band and alternating value, with reflection exchanging the two. These operations alone cannot establish a bound on the band. [Replay](Readout44.log)

Use the [PolyParity](../zero-free-atlas-bridge/middle/PolyParity.lean) environment for this check.

~~~sh
lean -DwarningAsError=true -o Readout44.olean Readout44.lean && leanchecker Readout44
~~~

## Arithmetic and polynomial operations

[AtlasOpsAlgebra](AtlasOpsAlgebra.lean) proves that unwindowed swaps with disjoint prime supports commute. Three switches using (7, 11), (13, 19) and (17, 29) give eight distinct outputs from 1547. These pairs differ from the example at 1729. Overlap and windowing can each break commutation.

On polynomials, multiplication by z² commutes with reflection. Four successive shift choices indexed from zero, together with a reflection bit, give eight distinct polynomials whenever reflection changes the starting polynomial. Even projection is idempotent. Multiplication by z anticommutes with reflection. These statements concern operations before endpoint evaluation and give no uniform cancellation estimate.

[Axioms](AtlasOpsAlgebra.log) · [Kernel replay](replay44.log). Use the PolyParity environment.

~~~sh
lean -DwarningAsError=true -o AtlasOpsAlgebra.olean AtlasOpsAlgebra.lean && leanchecker AtlasOpsAlgebra
~~~

## The missing sites in neighboring bands

[Boundary45](Boundary45.lean) locates the four corners 91r, 133r, 143r and 209r relative to (X/2, X]. When only the lowest corner is absent, 209r ≤ X < 266r. When only the highest is absent, 143r ≤ X < 182r. The omitted site belongs to the neighboring band in each case. The arithmetic part uses the real character modulo five. [Replay](Boundary45.log)

Choose one prime from each pair (41, 43), (71, 73), (101, 103), and let r be their product. All eight lower corners are missing with the other corners present exactly for 67,573,253 ≤ X < 78,206,926. At X = 70,000,000 they form a cube under the three swaps in the band with cutoff 35,000,000. Flipping the first coordinate negates the signed term, so the sum over those eight sites vanishes.

[Scale45](Scale45.lean) scales both endpoints of that window by t. A live multiplier coprime to each of the eight sites preserves the zero sum. To preserve eligibility of any additional corner, coprimality is needed with that corner as well. [Replay](Scale45.log)

[PrimeBoundary45](PrimeBoundary45.lean) limits such constructions. Starting at Ar for prime r, a swap that introduces a new prime and ends at a multiple of A or B must remove r if A is positive and B is neither one nor prime and is coprime to Ar. Different inserted primes may still be possible. [Replay](PrimeBoundary45.log)

Use the PrimePairSwap environment described above.

~~~sh
for m in Boundary45 Scale45 PrimeBoundary45; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker "$m" || exit 1
done
~~~

### Finite checks and the targeted example

The [forecast](lock45.json) covered 13 cutoffs from 20,000 through 81,920,000 by doubling. The [finite run](trial45.log) reports 43 of 52 binary forecasts correct. No three-dimensional cube using those fixed pairs appeared in these 13 samples. The last row of the [data](boundary45.json) is a separate targeted example at 70,000,000. It contains one cube among 31,664 missing sites, with total signed sum −100 across the missing sites. The known example at 10,000 and this targeted cutoff both lie outside the score. Each data row lists the cutoff, number of missing sites, signed sum, square count and cube count, followed by a sample square and cube when present. The [prime survey](prime45.py) and [its results](prime45.log) are separate finite observations. No uniform cancellation estimate follows.

The [freeze script](lock45.py) and [enumeration](trial45.py) require FVLT JEPA. Run in a scratch copy with a fresh local JEPA database, directing the output of lock45.py to lock45.json before running trial45.py against that same database. The archived identifiers describe the historical run. The chain check covers the experiment record, not the correctness of the arithmetic.

## Dilation by 13/19

[Dilation46](Dilation46.lean) uses squarefree cofactors r coprime to 30 × 91 × 209 and the real character modulo five. The equation 19r = 13s would align the two windows at the same cutoff. It cannot hold for an eligible r, since 13 would divide r. Instead we keep the cofactor and change the cutoff. The multipliers 91 and 209 each preserve the signed term. For the corresponding restricted prefix F, the exact identities are

- L(X) = F(⌊X/209⌋) − F(⌊X/266⌋)
- H(X) = F(⌊X/143⌋) − F(⌊X/182⌋)
- L(X) = H(⌊13X/19⌋)
- F(n) = H(143n) + F(⌊11n/14⌋)

These are identities, with no estimate for the signed sum at a common height. [Replay](Dilation46.log). Use the Boundary45 environment.

~~~sh
lean -DwarningAsError=true -o Dilation46.olean Dilation46.lean && leanchecker Dilation46
~~~

The [freeze](lock46.json) specifies eleven cutoffs X = 120013 × 2^k + 37 for k from zero through ten. The [data](data46.json) list cutoff, low and high counts, L, H, their product, number of exact partners and H at the rescaled cutoff. [Finite run](trial46.log). Use the same JEPA procedure as above with [lock46.py](lock46.py) followed by [test46.py](test46.py). The finite signs are observations separate from the proofs.

[Witness46](Witness46.lean) gives a separate exact example at X = 3553. Both sides equal +1, disproving universal opposition at a common cutoff. This witness lies outside the eleven forecast cutoffs. [Replay](Witness46.log)

~~~sh
lean -DwarningAsError=true -o Witness46.olean Witness46.lean && leanchecker Witness46
~~~

## The square-root budget is equivalent

[Budget46](Budget46.lean) defines a budget as a bound on the absolute value at every natural n by C√n for some fixed nonnegative C. A budget on T = L + H implies one on F with constant 1200C. Conversely a budget on F gives one on T with constant 4C. These constants are sufficient, without a claim of optimality. Neither bound is established by this equivalence. [Replay](Budget46.log)

~~~sh
lean -DwarningAsError=true -o Budget46.olean Budget46.lean && leanchecker Budget46
~~~

The restricted cofactor prefix F here includes only squarefree r coprime to 30 × 91 × 209, weighted by μ(r) times the character modulo five. Both uniform bounds remain open.

### Comparator receipts

The [scaled cube challenge](boundaryGate.prefix) tests the scaled zero sum under its coprimality assumptions. [Result](boundaryGate.log). The [dilation challenge](dilationGate.prefix) tests the equivalence statement with the same Budget definition. [Result](dilationGate.log). These are custom challenge prefixes ending before the proof. Acceptance checks application of the replayed results and supplies no independent estimate.

## Sixty cutoffs and a direct check of visible terms

The independent [audit](audit46.py) uses 60 cutoffs X = ⌊10⁶ × 120^(k/59)⌋ for k from 0 through 59. It verifies the rounded cutoffs by integer inequalities. For every eligible square with three corners in the band, the audit factors the three visible integers and the missing integer separately. Their totals add to zero at every sampled cutoff. Computing the visible total simply by negating the missing total would not test this equality.

For lower and upper missing sums L and H, put T = L + H. The frozen predictions were 38 cutoffs with opposite signs, 22 with reinforcement and a weighted ratio of 0.620. The [results](audit46.log) show 32 with opposite signs and 28 with reinforcement. In seven cases T² exceeds the missing count. The ratio Σ(T²/X) divided by Σ((L² + H²)/X) is approximately 1.014234. At X = 45,320,732, L = 123 and H = 181, giving T = 304 for 20,502 missing sites. These observations concern a finite sample. They do not settle either uniform square-root budget.

[Per-cutoff table](audit46.csv). Run the script in a scratch directory with Python 3 to regenerate the table and print the summary. This independent enumeration is separate from the Lean replay.

## Every positive power

[Dilation19Over13](Dilation19Over13.lean) uses a real cutoff Y and a filtered prefix A(Y) over squarefree positive r coprime to 30 × 91 × 209, weighted by the Möbius sign and the character modulo five. Set W(Y) = A(Y/11) − A(Y/14). The missing sum at X is W(X/19) + W(X/13). At 4000 both terms are +1. For every θ > 0 a uniform bound C X^θ for the missing sum transfers to A, with multiplier 143^θ / ((1 − (13/19)^θ)(1 − (11/14)^θ)). [Axioms](Dilation19Over13.log) · [Kernel replay](replay46.log)

[Power46](Power46.lean) identifies these functions with the integer sums at the floored cutoff. For each positive real θ, the existence of a uniform power bound of exponent θ for T is equivalent to its existence for F. The constant may depend on θ. No independent square-root estimate follows. [Replay](Power46.log)

Use the Dilation46 environment.

~~~sh
for m in Dilation19Over13 Power46; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker "$m" || exit 1
done
~~~

## Removing the fixed mask

Write S(d, X) for the sum of μ(n)χ(n) over 1 ≤ n ≤ X with gcd(n,d) = 1. Here χ is the real character modulo five. [Filter47](Filter47.lean) identifies F with S(30 × 91 × 209, X) and splits off multiples of any prime p coprime to d.

    S(d, X) = S(dp, X) − χ(p) S(dp, ⌊X/p⌋).

[Exponent47](Exponent47.lean) transfers a uniform power bound with exponent θ > 0 through one prime. Inserting a filter costs at most a factor 1/(1 − p^(−θ)) and removing it costs at most two. The seven primes are 2, 3, 5, 7, 11, 13 and 19. Combining this with Power46 gives the equivalence of the bounds for T and S(1, X). The character twist remains. Neither a saving for S(1, X) nor uniformity in a growing set of primes follows here.

Use the Power46 environment with Power46.olean on the import path. [Filter replay](Filter47.log) and [exponent replay](Exponent47.log).

~~~sh
lean -DwarningAsError=true -o Filter47.olean Filter47.lean && leanchecker Filter47
lean -DwarningAsError=true -o Exponent47.olean Exponent47.lean && leanchecker Exponent47
~~~

The [Comparator challenge](filterGate.prefix) tests the exact statement of stripFilters with the proof `exact Exponent47.stripFilters ht`. Its [acceptance record](filterGate.log) checks statement fidelity and replay. The proof itself is in Exponent47.

## Matching the first-pass residual

At each cutoff the [C++ program](eval_prime47.cpp) compares prime lists on the seven-prime filtered support. In the descending run, scan eligible primes from the largest down, pairing each prime if possible with the last available prime of opposite character. For a squarefree integer use the first pair with precisely one member dividing the integer. A swap that exceeds the cutoff is a leak. If there is no eligible pair, the integer is unhit. The [results](prime47_results.json) count matched **integers** on this first pass. An [independent Python enumeration](audit47.py) reconstructs that pass by generating products in increasing prime order. See its [data](audit47.json) and [log](audit47.log).

On the already known unhit and leaking populations, the [follow-up freeze](lock47.json) preceded the search for new edges. Join two remaining integers if they have opposite signs and deleting one prime from each leaves the same cofactor. The first-pass pairs stay fixed.

| Cutoff | Unhit | Leaks | Forecast left | New pairs | Left | Signed sum left |
|---:|---:|---:|---:|---:|---:|---:|
| 2,000,000 | 573 | 2,591 | 1,200 | 1,197 | 770 | 26 |
| 10,000,000 | 1,390 | 9,747 | 4,000 | 4,368 | 2,401 | 233 |

The [matching and vertex cover](matching47.json) have equal size in each graph. Every edge meets the cover, so no disjoint matching in **that residual graph** can use more edges. This leaves open the effect of changing the initial pairs, allowing other moves or increasing the cutoff. These are finite program checks. The Lean statements have their own hypotheses and do not certify the JSON.

To reproduce the finite checks use a scratch directory with Python 3, NetworkX and the linked scripts. Run [residual47.py](residual47.py) then [match47.py](match47.py) with assertions enabled. Compare the [residual populations](residual47.json) and [log](matching47.log). Optimal covers and matchings can vary. To repeat the forecast protocol in a fresh FVLT JEPA database, redirect the output of [lock47.py](lock47.py) to lock47.json before the matching run and execute [score47.py](score47.py) afterwards. This produces a new receipt.

## First-hit cancellation and disjoint rematching

[FilteredPrefixInvolution](FilteredPrefixInvolution.lean) separates the least-prime triangle cost from the signed prefix, proves exact cancellation of matched terms under valid first-hit exchanges, and bounds the contribution left after using a single pair. Appending choices at the end leaves existing leaks in place. [Dependencies](FilteredPrefixInvolution.log) and [replay hashes](replay47.log).

[Rematch47](Rematch47.lean) proves that a cover bounds the size of any disjoint matching it hits and that disjoint opposite pairs leave the signed residual unchanged. [Replay](Rematch47.log). For the finite graphs, run [verify47.py](verify47.py) with Python 3.10 or later in the directory containing matching47.json and residual47.json. The [independent cover check](verify47.log) needs no graph library and takes the supplied residual weights and factorizations as inputs. No estimate uniform in the cutoff follows from these two computations.

Use the Dilation46 environment with its compiled dependencies on the import path.

~~~sh
lean -DwarningAsError=true -o FilteredPrefixInvolution.olean FilteredPrefixInvolution.lean && leanchecker FilteredPrefixInvolution
lean -DwarningAsError=true -o Rematch47.olean Rematch47.lean && leanchecker Rematch47
~~~

## Freeing all earlier matches

Use the Lean environment above after building the round 47 imports. Compile and run leanchecker on Rewire48, MicaPacking48, Isolated48 and Bridge48 in that order. Run lean on AuditMicaPacking48.lean and Refs48.lean for the axioms and direct proof reference lists. Mica's original Rewire48 namespace and module are renamed MicaPacking48 to avoid a name collision. comparator_gate.json pertains to its original name. The two Comparator gates verify implications only. The numerical results below are external to Lean.

Build rewire48.cpp with C++17 and optimization. Supply 500000 1500000 4000000 15000000 as arguments for fresh_results.json. The frozen forecasts for the unmatched counts were 130, 185, 310 and 640. The optima were 152, 223, 365 and 699. All four predictions of zero additional loss and a strict square-root pass held. The follow-up arguments 2000000 10000000 give back48.json. Matching and cover agree. The separate layer48.py JEPA study tests a necessary condition only.

Run python3 witness48.py to enumerate the entire 30-factor layer at the X in Isolated48. The largest possible prime is bounded by dividing X by the product of the first 29 allowed primes. The recursion lists increasing prime tuples, pruning when the smallest possible completion exceeds X. Rows show index, sign, primes outside the common core, and neighbors. Four of each sign occur. Row 5 is isolated and three pairs (0,3), (1,4), (2,6) attain the minimum of two unmatched in this layer. Lean proves eligibility and compulsory survival of that vertex in every full matching. The eight-row census is a separate computation. This refutes universal saturation of the layer imbalance lower bound. The eventual square-root estimate remains open.

## Isolated vertices across all layers

[Proof and reproduction details](ISO49.md) · [Isolation criterion](IsolatedCriterion49.lean) · [Rank bound](Rank49.lean) · [Sign balance](Balance49.lean) · [Progression transfer](Progression49.lean) · [Counting every layer](Total49.lean) · [Direct references](Refs49.log)

The bound concerns eligible integers with no legal neighbor. For all natural X their count is at most √X, strictly below it for X > 1. Lean checks the implication from two external inputs. Through eight billion the [segmented sieve](Ranks49.cpp) and [independent implementation](VerifyRanks49.cpp) check the required prime ranks and sign split. Above that cutoff the grouped prime counts use Theorem 1.4 of Bennett, Martin, O'Bryant and Rechnitzer. The [nine finite examples](evidence49.json) include the previously known 30-prime case. The cost of unmatched vertices that do have neighbors remains open.
