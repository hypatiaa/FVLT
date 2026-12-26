# The Arithmetic Atlas · Prime occupation

## What survived proof

Write Lk for the sum of μ(n)χ(n) on X/2 < n ≤ X with n coprime to 6 and exactly k prime factors on squarefree support. Let D count nonzero terms, V = ΣLk and B = Σ|Lk|.

[LayerBalance](LayerBalance.lean) formally splits D−|V| into cancellation within the layers D−B and compensation across layers B−|V|. Every valid disjoint opposite-character prime exchange preserves the occupation number. B is bounded below by |V| and by |L1|, and above by the number of unhit terms plus exits. The power-saving transfer to prefix sums still assumes the bound on B. [Replay](LayerBalance.log).

[Parity40](Parity40.lean) and [Character40](Character40.lean) establish a different estimate. For any nonprincipal integer Dirichlet character of positive level T, let E and O collect the signed even and odd layers. Include the coprime-to-six mask in the character, for example by lifting a nonprincipal quadratic character modulo q coprime to six to level T=6q. The Lean theorem starts with the resulting character with nonprincipality assumed. The two modules use integer and real formulations respectively for the parity and layer developments. They are checked separately.

    |E−O| ≤ 2 T floor(sqrt X)
    |E|+|O| = max(|V|, |E−O|)

Indeed, multiplication by the parity sign removes μ on squarefree support. Expand the squarefree indicator as the sum of μ(d) over d² dividing n. For each d the resulting interval of character values has complete periods summing to zero and two endpoints costing at most 2T. This bounds both |V−2E| and |V−2O|. For fixed T a large V above this threshold forces reinforcement of the two parity totals. It gives no comparable bound on V or B. At the finite heights tested the explicit constant can be very loose.

[Lean replay](Character40.log) · [Comparator](crossGate.log) · [frozen template](crossGate.prefix). The isolated Comparator applies the replayed theorem and rejects an altered exponent. No principal window, RH or GRH estimate enters these arguments.

## Trials

[JEPA receipt excerpt](layer-receipt.json) · [Measurements](layer_results.json) · [Independent Sage check](verify40.log). At X=4000000, in discriminant order 5, −163, 7213, 8752453 the tuples (D,B,V,E,O) were

    506600   308   −288   −147   −141
    604216  1828  −1526   −777   −749
    607840  4064   3862   1955   1907
    605650  2696    −38   −249    211

For the last row the six layer sums are −47, −497, −823, 231, 1081, 17. The between-layer reduction was 2658 of 2696. The forecasts missed all twelve exact ppm values. The earlier ordering control had already evaluated V for 5 and −163 at this X. Those totals are retrospective controls, not blind evidence. The independent Sage reconstruction refactored the integers and confirmed the layer counts and sums, not the swap assignments.

[Separate freeze](lock40.json) · [Reveal](reveal40.log) · [All layers](data40.json). For q=13,29,53 at X=300007,1200023,4800101 all 27 binary predictions held. Every band had |E−O|<|V|, B²≤4X and 2|L1|<B. Seven had B=|V|. These are finite observations. D=7213 in the four-character experiment already exceeds the heuristic B≤2√X.

## Returning to the signed endpoint

[Endpoint41](Endpoint41.lean) starts with the squarefree restriction of a nonprincipal integer Dirichlet character of positive level T. A sign flip at multiples of p subtracts twice the subtotal on those multiples. Rescaling and excluding repetitions bounds the cost of a prime flip by a factor 1 + 2/(√p − 1) in the square-root envelope. A fixed finite set has a fixed product cost.

Turning every prime through X restores the exact signed sum. The resulting upper bound is

    2T √X ∏_{p ≤ X} (1 + 2/(√p − 1)).

The product now depends on X. The theorem supplies neither a uniform square-root constant nor a power saving. [Replay](Endpoint41.log).

[Price41](Price41.lean) shows that the product times √X alone is at least X/24 at every multiple of twelve. This lower bound concerns the price of the estimate, not the magnitude of the signed sum. [Replay](Price41.log).

For quadratic characters modulo 17, 41 and 73 masked to entries coprime to six, the nine [measured bands](data41.json) met all three [frozen thresholds](lock41.json). The extra tests found an initial zero with a nonzero signed endpoint for each modulus. [Reveal](trial41.log). In each seven-entry record the fields are modulus, height, initial sum, sum after flips through √X, final sum, absolute work over primes in (X/2, X] and signed increment on those primes. Each four-entry record gives modulus, height, initial and final sums. These are finite observations.

The [price challenge](priceGate.prefix) applies the replayed lower bound at multiples of twelve. [Comparator receipt](priceGate.log).

## Dirichlet convolution

[Collapse41](Collapse41.lean) expresses the squarefree indicator as the Dirichlet convolution of the constant one function on positive integers with the arithmetic function supported on squares and taking value μ(r) at r². Convolving the indicator with μ leaves exactly that square-supported function. This is an exact identity under Dirichlet convolution, distinct from a pointwise product or an estimate of a dyadic sum. [Replay](Collapse41.log).

## The occupation polynomial

[PolyParity](PolyParity.lean) evaluates the polynomial of signed layer totals at +1 and −1. These are E + O and E − O. For the completely multiplicative QuadChar model, assume the character masked to entries coprime to six has a positive period T and zero sum over a period. Then |P(−1)| ≤ T floor(√X). The explicit comparison of |P(1)| with 2|E| uses the weaker error 2T floor(√X) in both directions and supplies no independent bound on either quantity.

The masked convolution is supported on squares. A separate abstract inverse pair illustrates why a convolution identity alone cannot transfer a dyadic envelope. This example is not a character counterexample. [Replay](PolyParity.log).
