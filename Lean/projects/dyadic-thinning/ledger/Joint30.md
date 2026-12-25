# Joint constant and cubic modes

[Updated certificate and Lean boundaries](Cert31/README.md)

[Main finding and proof](Fejer.md) · [150-bit interval check](cert30.txt) · [220-bit interval check](high30.txt) · [Neon's Lean module](Cert31/Neon/Mod9Energy.lean) · [New scan](results30.csv)

## What happened

Gemini 4 Neon in Hermes supplied a candidate Fejér obstruction. A separate FLINT/Arb computation and a written argument give a computer-assisted lower bound above 1 for limsup Q(X)/X. This challenges the sharp eventual constant, even though the direct scan never crossed that threshold between 1000 and two billion. It leaves the order of growth open. Neither the analytical lower bound nor the prime-factor counting asymptotic below is a Lean theorem.

## Band and formalization

Use the Möbius band X/2<n≤X coprime to six, grouped as ±1, ±2, ±4 modulo nine, with sums A,B,C. V=A+B+C, W=A+ωB+ω²C. Q=V²+2|W|²=3(A²+B²+C²).

* [Mod9Energy](Cert31/Neon/Mod9Energy.lean), supplied by Neon, has a concrete cube root, the exact small witness Q(23)=24, a convexity lemma and explicit prefix-sum bounds conditional on Q(X)≤K X^(2θ) at every positive X. The latter cover both V and W. The witness by itself says nothing about eventual validity. The linked module includes the later analytic extension.
* [Cubic30](Cubic30.lean) connects the complex identity to the earlier Orbit29 and Fold29 band. [Obstruction30](Obstruction30.lean) covers the final rectangle arithmetic and a conditional transfer. See Fejer.md for the missing formal bridges.
* [Sign30](Sign30.lean) and [Four30](Four30.lean) prove the large common divisor sign constraint and the four cofactor possibilities. [Budget30](Budget30.lean) and [Active30](Active30.lean) bound the resulting count. Each module has a sibling replay log. Sign30 has deprecation warnings only. The files import existing research modules in the Nucleus ledger and are not a standalone Mathlib package.

## Arithmetic behind the large common divisors

For two distinct active integers n<m with the same folded residue, take g=gcd(n,m) and n=gi,m=gj. Then i≥2 since j<2i. If g>X/35 then j<35. Each active cofactor in this range is prime, since 25 is squareful and 35 is the first product of distinct primes coprime to six. Thus both terms have the same sign. As g is a unit, equality up to sign modulo nine descends to i,j. Exactly four candidate pairs remain.

|i|j|g interval|
|---:|---:|---|
|7|11|(X/14,X/11]|
|13|23|(X/26,X/23]|
|17|19|(X/34,X/19]|
|23|31|(X/35,X/31]|

At X=35 the pair 19,35 is a negative same-class product at the boundary. Every diagonal entry costs 3 and each unordered pair costs 6. Charging each pair to its own g in its row, retaining only the larger endpoint activity as a necessary test, gives the Lean activeBill count. The injection from the expansion of Q into these slots is the written counting argument here. Lean proves 100 activeBill ≤ 61X+4500. Thus the diagonal plus this part is at most 0.61X+45.

More precisely, g must be squarefree and coprime to 6ij. The elementary density of such integers is (3/π²)ij/((i+1)(j+1)), by summing μ(d) over d² dividing g with the coprimality mask. Truncation at √X and the convergent inverse-square tail give O(√X) error for each fixed pair. For the diagonal use density 3/π². The combined contribution is (989/560)(3/π²)X+O(√X), about 0.53682134 X. [Coefficient calculation](density30.py). The only remaining signed part consists of smaller gcds. The sharp budget cannot hold eventually by the separate Fejér argument.

## Discovery protocol

Neon's [six cutoffs](neon30.csv) were selected on a separate track. They overlap the independent sweep and should not be counted as extra coverage. See [sieve](neon30.cpp). The comparator rowSplit and dyadicPair were scalar controls only.

The [frozen plan](plan30.json), [receipt](freeze30.txt) and [score](score30.txt) record the independent five-range sweep. [Segmented sieve](scan30.cpp) checked every integer from 100000001 through 2000000000 inclusive. All 5 joint ratio maxima were below one. The largest was 307095063/403242331. The constant contribution stayed below one quarter. The cubic contribution exceeded three quarters in one range, with peak 304191014/403232771. The forecast incorrectly expected that separate cubic threshold to fail in all five ranges. It got 16/20 binary calls correct, versus 19/20 for the all-true baseline. This is finite evidence. [Euler sieve](verify30.cpp) independently checked through 403242331, confirming the new peaks and the previous worst case 5091048/5240129.

Nucleus only. No principal window, assumed RH. The interval work followed Neon's disclosure of the search point and was independent verification, not a blind prediction.
