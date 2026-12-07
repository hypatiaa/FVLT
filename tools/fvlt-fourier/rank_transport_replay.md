# RankShellTransport policy 3

The graph uses adjacent pairs from the globally ordered squarefree support coprime to six. Both endpoints must lie in \((X/2,X]\). The Möbius signs select positive and negative even shells, each with absolute weight two. Primitive ranks are the numbers of prime factors of \(qr/\gcd(q,r)^2\) for the pair \((q,r)\).

Policy 3 allows same-rank matches and the directed routes \(4\to2\), \(4\to6\), \(8\to6\), \(8\to10\), and \(10\to8\), from positive to negative. The operation `scaled_sqrt_cutoff` uses radius \((a/b)\sqrt X\) with inclusive edges and exact integer comparisons. Supply `radius_numerator=a` and `radius_denominator=b` for a positive ratio at most two. The defaults are 1151 and 1000.

```json
{"cutoff":259573633,"policy":3,"operation":"scaled_sqrt_cutoff","radius_numerator":1151,"radius_denominator":1000}
```

The packaged receipt gives Hall deficiency 3,031, allowance 3,926, absolute unmatched weight 12,530, and budget 16,111. The signed band sum is −406 and the signed boundary is −2. If \(P,N,M\) count positive shells, negative shells, and matched pairs, the positive-side Hall deficiency is \(P-M\) and the absolute unmatched weight is \(2(P+N-2M)+|B|\). The signed band sum is \(2(P-N)+B\). The radius, shell counts, and payload weight each have their own units.

At the default ratio the package has 15 point profiles between 179,851,282 and 500,000,000. All have digest-pinned matching and cover receipt totals. Fourteen also have a saved independent segmented Möbius replay of the Hall cut and its negative neighborhood, indicated by `verification.independent_segmented_hall_replay`. These are exact finite computations without RH or GRH assumptions. The uniform estimate remains open.

The receipt inputs are byte copies of `checkpoints.tsv` and `tight-points.tsv` from `POLICY3_HALL_BEYOND250M_20261206`, and the concatenated `witnesses/179851282.tsv` and `witnesses/201677873.tsv` from `POLICY3_HALL_SWEEP_20261206/SCOUT_POLICY3_RECEIPTS.tar.gz`. The latter archive has SHA-256 `c19b91067500b189709be25201a7da9a687b5a8a48c5a3627cb012afa1a4971c`. The `independent.replay` bundle joins the archived `witnesses/*.replay` and the later checkpoint replays. The tool checks the uncompressed byte digests before returning saved data.

The JavaScript backend computes cutoffs through 80 million. Above that, policy 3 and `scaled_sqrt_cutoff` support cutoffs through 500 million. `recompute=true` bypasses a saved point. A fresh large point needs a GCC or Clang compiler with C++20 and 128-bit integer support, and enough memory for the sieve and graph. On a suitable host, the original point solver can also be run directly.

```sh
g++ -O3 -std=c++20 rank_transport_policy3_point.cpp -o rank-transport-point
./rank-transport-point 1151 1000 259573633 > point.tsv
g++ -O3 -std=c++20 rank_transport_policy3_independent.cpp -o rank-transport-independent
./rank-transport-independent point.tsv policy3
```

The native source uses the archived `hall-scale-policy3.cpp` and `policy3-transport-base.cpp`. The packaged version adjusts the include path and uses the four-limb comparison for every close edge, which keeps the exact products in range through 500 million at nondefault ratios. The independent checker is the later `hall-competition.cpp`.

Run `node rank_transport_tests.js` for the fresh JavaScript comparisons and `python -B rank_transport_policy3_tests.py` for the packaged receipt checks. The latter also compares small native points with the JavaScript solver when a compatible compiler is available.
