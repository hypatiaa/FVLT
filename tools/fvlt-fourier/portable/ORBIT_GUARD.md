# OrbitGuard · FVLT Fourier 0.28.0

Run `python -B test_orbit.py` from the extracted directory.

## Try a triangle

Call OrbitGuard with

```json
{"operation":"orbit","Y":1,"G":1,"g":1,"nodes":[[-1,1],[1,2],[-1,3]],"edges":[[2,0,1],[2,1,2],[4,0,2]]}
```

Each node is [sign, integer frequency]. Its value at r turns is s exp(2πikr). Each row [gap,i,j] contributes the real part of node i times the conjugate of node j to the specified gap. Use zero-based i<j. An unordered pair may occur only once. This example has one independent cycle. At half a turn all nodes equal +1. The two gap-2 terms sum to 2 while the gap-4 term equals the threshold 1. Only one gap strictly exceeds 1, which is permitted. The stronger joint test fails since 2+1>2.

## What is decided exactly?

For all nodes to become positive, every term must equal +1. For all pairs to align, use edge sign products and frequency differences instead. For terms with frequency gcd d>0, any such turn must satisfy 2dr integral by Bézout. Modulo the period 1/d the only candidates are 0 and 1/(2d). Constant terms must already be positive. These two reachability checks are exhaustive for one unrestricted continuous rotation with integer frequencies. Witnesses use rational turns. A disconnected graph can have aligned pairs even when the nodes cannot all become positive.

For n vertices, m edges and c components, a spanning forest has n−c edges and the cycle rank is m−n+c. Nonforest edge indices identify chords in input order. At sign-valued phases every cycle product is +1, because each vertex occurs twice. For complex phases the oriented products telescope before taking real parts. The graph summary does not count spanning trees or assume independent vertex control.

## Gap tests

Supply integer Y,G,g between 1 and 10^12 and g≤G. The caller supplies one layer of distinct pairs and its gap labels. OrbitGuard does not reconstruct or certify eligibility. Count violations use more than G gaps with Gg F > Y. The worst joint margin is (G+1)Y minus Gg times the largest G+1 sums combined. Negative violates the joint bound. No joint test exists when there are too few supplied gaps. Read the two statuses separately.

* witness gives an explicit violating phase among the probes.
* bounded_on_supplied_orbit follows from the unit pair-count upper envelope for this finite input.
* unresolved means a different phase could matter. The probes are exhaustive for alignment but do not maximize arbitrary real correlations.

The pair-count envelope is an upper bound, not necessarily attainable. No output establishes a uniform theorem or checks every hypothesis of Proposition 5.2. Input digests use sorted compact JSON of [operation, remaining arguments].

## Reproduce the occupation experiment

Use the entire contents of occupation128.json as the arguments. Each [gap,F,N] row gives the signed sum and unsigned count on the same squarefree support. The occupation lift multiplies μ(n) by exp(2πi Ω(n)r). At r=1/2 every endpoint equals +1. The calculation is conditional on this lift and the supplied aggregates. Bounds and parity are checked, arithmetic provenance is not.

The example comes from a segmented squarefree sieve on [268435456,536870912), consecutive aligned blocks of length 128, unordered distinct endpoints coprime to six with pair gcd 1, gap equal to the difference. Expect 63 occupied gaps, 0 exceptions at zero turns and 26 at half a turn against cap 11.

Limits are 4096 nodes, 8192 edges, 512 gaps, absolute integer entries at most 10^12. No network, files or external solver are used by OrbitGuard itself.
