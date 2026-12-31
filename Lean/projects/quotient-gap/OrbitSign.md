# What a mirror intersection can cancel

[Lean](OrbitSign.lean) · [Nucleus replay](OrbitSign.log) · [Exact experiment](orbit131.py) · [Proof path](FVLTPath.md)

**Open.** The unsigned arithmetic data consisting of the geometric oriented determinant and the sum of two ranked ticks do not determine the Möbius product. A collision gives an exact four-site cancellation across every conductor. This does not bound the remaining signed sum.

## Orientation

Use the [mirror encoding](RowMirror.md) of two distinct ordered-by-size sites a < b. With g = gcd(a,b), put p = (a+b)/(2g) and q = (b−a)/(2g). The winding vectors (p,q) and (p,−q) have determinant −2pq. All intersections on their common torus have the same local orientation because the tangent directions are constant in turn coordinates. This counts intersections on the torus, allowing independent times. It does not give a linking number of disjoint curves in space.

Orient the two vectors by supplied signs u and v. Their determinant becomes −2pq uv. Dividing by −2pq recovers uv. Taking u = μ(a), v = μ(b) puts the sign in by hand. Reversing both leaves the determinant unchanged.

## Worked lattice at n = 216

Use the full [ranked clock](OrientedClock.md) with 47 sites, Q = 128 and N = 768. No refresh. Each site occurs once in the following two pairs.

| a,b | g | p,q | determinant | J(a), J(b) | μ(a)μ(b) |
|---|---:|---|---:|---|---:|
| 329,331 | 1 | 330,1 | −660 | 129,133 | −1 |
| 305,355 | 5 | 66,5 | −660 | 60,202 | +1 |

Here 329 = 7 × 47, 331 is prime, 305 = 5 × 61 and 355 = 5 × 71. Both products exceed 2n², so K = 1. Both tick sums are 262. The two ordered orientations of each pair contribute −2 and +2 in total. The gcd and the full winding vectors distinguish these pairs. The counterexample concerns only determinant and tick sum.

At frequency k each forward term carries exactly the same phase exp(−2π i k · 262/768). Consequently even before summing over k the two sign-weighted terms cancel. The reverse terms give the same identity and spend no new site. For the [successive conductor](SuccessiveClock.md) strip mask these are the exact coefficients of either forward term before its sign.

| d | 3 | 6 | 12 | 24 | 48 | 96 | 192 | 384 | 768 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| coefficient | 1/1536 | −1/512 | −1/256 | 1/64 | 1/32 | 0 | 1/8 | 0 | −1/2 |

They sum to −1/3, offsetting the constant strip coefficient 1/3 for each pair. The unmasked constant 1 remains. The opposite signs then cancel that constant too. This does not require the original estimate, principal window, RH or GRH.

## A capacity obstruction

Sort unordered pairs by the key (determinant, exact signed tick sum). Within each key compare opposite products. The last column greedily reserves all four sites globally. The count is a lower bound on the optimum. A match removes two pair terms, without deleting the sites from any other term.

| n | sites | unordered pairs | distinct keys | matches ignoring capacity | greedy disjoint |
|---:|---:|---:|---:|---:|---:|
| 40 | 9 | 36 | 36 | 0 | 0 |
| 216 | 47 | 1081 | 1080 | 1 | 1 |
| 900 | 201 | 20100 | 20099 | 0 | 0 |
| 2000 | 447 | 99681 | 99670 | 7 | 6 |
| 5000 | 1117 | 623286 | 623245 | 19 | 17 |

Each four-site block handles at most eight units of absolute mass, since the two unordered pairs each have two orientations and K ≤ 2. D sites permit at most D/4 blocks, hence at most 2D units. The remaining off-diagonal absolute mass is at least D(D−1)−2D. Thus this local method followed by an absolute estimate cannot suffice on a dense population. The signed remainder is still free to cancel.

The [joint gain test](SuccessiveClock.md) retains entire signed conductors. Applying its linear folds to this two-pair difference gives zero in every block, so it leaves the full signed block totals unchanged. No bound on the joint quadratic cost follows. It is important here to keep the original energy normalization. Deleting all four sites would change their other interactions.

Lean verifies determinant algebra, the stated numerical winding and strip comparisons, impossibility of a sign decoder for the two supplied outputs, cancellation for every common readout in an additive commutative group, and the eight-unit bound per block. The site enumeration, ranks and fold table are exact Python checks. Torus interpretation and disjoint capacity counting are hand arguments.
