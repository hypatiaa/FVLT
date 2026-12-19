# Does reversing the density sign control the García residual?

[Lean](Scale.lean) · [Nucleus replay](scale.log) · [Scores](results.txt) · [Fixed bands](sweep.csv) · [Moving cutoffs](ladder_out.csv)

Write R = H + N C(Y) and D = L − N C(Y). The exact decomposition is

    R(N,Y) = V(N)^2 − Q(N) − D(N,Y).

Here H and L count ordered high and low pairs through twice the weight of each unordered pair. Q is the diagonal. C is a signed real density. Its sign reversals are the meaning of phase here.

## What the proof buys

At fixed N, any linear combination of R retains V²−Q multiplied by the sum of its weights. Zero-sum weights erase that quantity altogether. A normalized average retains all of it. Across different N, after adding back D and Q the terms are nonnegative squares, so any nonnegative aggregate must pay for each weighted square. Signed weights across different N would require an additional pointwise recovery argument.

uniform_changes proves a uniform Oε(N^(1+ε)) bound on changes of R between any two heights satisfying 2Y ≤ N and Y³ ≤ N. This uses the low-count estimate and needs no reversal hypothesis. uniform_equivalence proves that the one-sided uniform upper bound on R at the cube-root cutoff is equivalent to the same order upper bound on V², for all positive exponent losses and all integer N ≥ 2. The original band-sum exponent follows by taking square roots and rescaling ε. No principal window enters this chain.

## Masked experiments

This is a deterministic latent prediction experiment with no trained encoder. predict.py saved the density-only forecasts before scale.cpp ran. At N=100000, 200000, 400000 and 800000 the height sweep 8000 through 12000 deliberately crosses the 47 previously identified density sign changes. All these heights are outside the cube-root bound. Both H and R stayed negative throughout. The raw forecast −NC lacked the band-specific offset. As a secondary diagnostic, predicting the next H by adding −N times the change in C to the previous H improved mean absolute error over persistence at all four cutoffs. This latter comparison uses the observed previous value and is exploratory.

Separately ladder.py froze forecasts at 10 actual cube-root cutoffs, N=2^16 through 2^25. These heights are 40 through 322, below the reversal region. The absolute normalized density defect was below 0.000564. No growth conclusion follows from this sample. The C++ programs enumerate L by reduced ratios and compute H from the exact square identity. They do not directly enumerate the high population. Density values are floating-point estimates.

## What is invisible

For 2Y ≤ N no low pair touches a band prime. Changing all those prime signs preserves every low-pair input and every individual square. The band square changes by 4PS where P counts band primes and S sums the remaining signs. At N=33554432 the band sum changes from −1208 to 1970428. The control violates the Möbius prime rule, so it only tests information loss under projection. The actual prime signs are known. What needs independent arithmetic input is how nearly S tracks P. A proof using relationships beyond these projected observations remains possible.

## Reproduction

Run predict.py and ladder.py with NumPy. Build scale.cpp and ladder.cpp using g++ -O3 -std=c++17 and save stdout respectively as sweep.csv and ladder_out.csv. Run score.py with the original forecast files preserved (CSV uses CRLF). For Lean run python3 replay.py in the parent folder using its pinned Linux toolchain. The verification receipt covers Lean only.
