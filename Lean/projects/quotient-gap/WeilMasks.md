# Where the Weil crossing estimate enters

[Lean](WeilMasks.lean) · [Replay](WeilMasks.log) · [Exact examples](weil124.py) · [Joint refinement](JointFold.md)

## Source audit

This is a comparison with the candidate GLn source at 9924a353. The FVLT replay does not import that project or certify its conclusions.

* [Primes.Weil and its quantifiers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Defs/Code.lean#L41-L49) use a nonnegative balanced bump chosen inside a prescribed neighborhood and an eventual upper bound on a weighted prime autocorrelation. This does not give estimates for arbitrary signed tests changing with n.
* [The rank argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L8-L62) bounds excess by two heights using disjoint profiles, trivial intersection and lower bounds for ranks of multiples. The Bézout argument also uses area bounds and simultaneous conditions. [The two shifted profiles](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L65-L84) are scaled together.
* [The crossing integrand](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Integrals.lean#L9) includes two square penalties. [crossings_of_bezout](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Integrals.lean#L103-L127) takes the inverse square root of the exponential scale only after a global upper estimate. [The prime transfer](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Theorems.lean#L17-L36) uses orbit and independence inputs.

## Finite test

Use the original ordered weights w(a,b)=μ(a)μ(b)K(a,b), where K is one plus the strip bonus. Let W be their sum, B the sum of absolute values, m=B/n². Then 0≤m≤2 for the site band. Split terms into nonnegative totals P and N by sign. No term pays into both. Distinct terms still share endpoints. The two doubled totals are B+W and B−W.

Model the right side of the crossing estimate with exponential scale n², squared bump mass m and height allowance D. The model treats the correction as E n before multiplication by h. Constructing such controlled corrections from FVLT remains an assumption. For either signed excess u=W or u=−W consider

    h(n²m + u − E n) ≤ (1+h)m + D + h n² ((1+h)m + D h).

The exact slack, right minus left, is

    (m+D)(1−hn)² + h [m + (2(m+D)+E)n − u].

For n positive and m+D nonnegative, both inequalities for all h>0 are equivalent to

    |W| ≤ m + (2(m+D)+E)n.

Equality of the first square to zero at h=1/n explains the scale. The family is not an independent hypothesis giving a cheaper route. This is a statement about the finite model, not an equivalence with the GLn theorem. The missing input is an independent excess bound for each sign with the same main term and bounded corrections. JointFold separates individual interactions, but supplies no rank estimate for their aggregate.

## A stronger transfer fails

Test the same claim on arbitrary balanced restrictions of the actual squarefree unit sites. Take r low sites in (n,1.10n] with sign x and r sites of sign −x in either [1.25n,1.35n] or [1.50n,1.60n]. The two strip matrices on these groups are respectively

    1 1       1 2
    1 2       2 1

Each site list has signed sum zero. The ordered forms give r² and −2r². Thus removing a constant kernel cannot repair either direction of the sign problem. The tests can use disjoint site sets. This says nothing about whether they are legal residuals of a specific removal algorithm.

**Hand proof of scale for unrestricted masks.** Set n=100T and P=6·103·133·155. Choose squarefree t in (T,1.01T] congruent to 1 modulo P. Such t have positive lower density in these intervals. Indeed there are L=0.01T/P+O(1) candidates. For each d from 2 through √(1.01T), at most L/d²+1 candidates are divisible by d², since either d is coprime to P or there are none. The sum of 1/d² from 2 onward is at most 1/4+∫₂^∞ x⁻² dx=3/4. At least L/4−O(√T) remain. Take a common Möbius sign on at least half and split these into two equal groups, discarding at most one. Use 103t and 133t in the first group and 103t and 155t in the second. The multipliers are prime 103, 7·19 and 5·31. Each is coprime to t and to six. This gives r proportional to n, distinct sites in the stated bands and the required signs. The two restricted forms therefore have quadratic magnitude. The construction rules out a uniform bound over arbitrary masks, leaving the actual full-band question open.

## Integer checks

The script uses an independent selection of disjoint masks, positive low sites and negative partners. B and W refer to the full unmasked lattice.

|n|sites|B|W|r|low and middle|low and high|
|---:|---:|---:|---:|---:|---:|---:|
|899|201|58532|240|6|36|−72|
|900|201|58574|254|7|49|−98|
|901|201|58564|352|6|36|−72|
|1800|400|231036|104|14|196|−392|
|3600|802|929089|149|24|576|−1152|
|7200|1601|3705645|185|57|3249|−6498|

Lean proves the finite scale, slack, equivalence, positive splitting, block values and conditional mask formulas. The count argument is by hand and the table is Python. No principal window, RH, GRH or prior W bound was used. No endpoint-disjoint compensation or uniform full-band estimate is claimed.
