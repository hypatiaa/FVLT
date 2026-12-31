# How long can one sign persist?

[Lean](ShortOffset.lean) · [Nucleus replay](ShortOffset.log) · [Exact checks](short160.py) · [OffsetMean](OffsetMean.md) · [Short interval source route](RealStartsAudit.md)

## Local signed average (hand argument)

Use the actual Möbius signs on squarefree sites coprime to six in (n,√3 n]. Keep the shared and lone corrections E_H(n) defined in OffsetMean. For each raw cutoff t the weight is the signed mass of sites in (t−(t mod H),t] inside the band. The coefficient is the upper site sign minus the lower site sign with absent readings zero. Choose either part separately or their sum. The integer mesh H is fixed over the averaging interval.

For fixed A>0 and every integer interval I of length Y in (N,2N], with L=log N and

    √N L^(A+2) ≤ Y ≤ N,

the estimate is

    |Σ_{n∈I} E_H(n)| ≪_A H N Y / L^A.

Thus for H≤L^B and any fixed ε>0 the signed mean is o(N) uniformly over windows of length at least N^(1/2+ε). In particular an excursion of size ≥ cN throughout such a window cannot retain one sign for fixed c>0 and large N. The scale √N here is the length of averaging, not a pointwise cancellation theorem. The bound permits rapid sign changes and isolated peaks. It does not control the coarse term or arbitrary survivor masks.

## Reduction and geometry

It suffices to treat Y≤N^0.9, since longer intervals partition into pieces of comparable length about N^0.9/2 or larger up to N^0.9. Add the absolute block totals. Write I=(X,X+Y]. Follow the [finite offset expansion](OffsetMean.lean). For each offset i<H the constraint n<t−i≤√3 n restricts n to an interval J_t inside I. It suffices to prove

    Σ_t |Σ_{n∈J_t} c(n,t)| ≪_A N Y / L^A

uniformly over arbitrary such intervals. This permits bounded weights of t including individual conductor phases. We charge no matching capacity to a second conductor. As before, handle the shared coefficients and the two whole boundaries separately, then subtract to obtain lone readings.

Use the ceiling counts in OffsetMean, with J_t represented by integer half-open endpoints. For a single site k the square root endpoints are √(2k(t+s)/T), T=3 or 4, s=0,1. For shared readings use the four families a=18k+u, b=24k+v from [ContactMean](ContactMean.md). The lower and upper roots are √(max(4a,3b)t/6) and √(min(4a,3b)(t+1)/6). Clip to J_t and to the site conditions on n. All relevant k,t are comparable to N. Each t has a bounded number of k intervals with fixed endpoint formulas. Each interval has length O(Y) since for a single boundary its site is within O(Y) of T X²/(2t), and for a contact the same holds for a and b with T=3 and 4 respectively. Conversely each k admits O(Y) consecutive possible t before additional masks. This follows by varying n across I and allowing a constant for floor endpoints, also for nonempty real intervals containing no integer. ShortOffset.span records the integer displacement estimate.

## Length and clipping

As in OffsetMean the intersection length has bounded size and bounded variation in k. A ceiling correction at a J_t endpoint is constant in k on each piece. Clipping at a site-dependent endpoint contributes only O(N) to the rounding errors since for fixed k that endpoint lies in the raw floor window for at most two adjacent t.

For the remaining length and constant terms we need single Möbius sums on all subprogressions of each O(Y) site interval. Apply [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Theorem 3.1(i)](https://arxiv.org/pdf/2411.05770v2#page=26) with zero twist and the [progression maximum (1.4)](https://arxiv.org/pdf/2411.05770v2#page=3). Place an interval of length 4CY around each center T X²/(2t), with C large enough to cover the site range even when its start is shifted right by up to one. These starts are comparable to N. Cover them by a bounded number of dyadic ranges with the same chosen length. The theorem applies since Y≥√N and Y≤N^0.9. Consecutive centers are separated by an absolute positive constant. The unit intervals of available starts have bounded overlap, so only O_D(N/L^D) centers can have every start exceptional. Every subprogression at a good center costs O_D(Y/L^D). Each bad center costs O(Y) before any sieve expansion.

For shared coefficients μ(b)μ²(a)−μ(a)μ²(b), discard a center if either coordinate is bad. At good centers expand the squarefree companion up to divisor L^(A+2). Each divisibility condition leaves a progression in the other site. Take D>2A+5 and use partial summation. For the tail, each site is used at O(Y) cutoffs. Summing multiples of d² for d>L^(A+2) costs O(Y(N/L^(A+2)+√N)). This proves the needed saving for these terms. No short interval estimate on the product of two Möbius signs was assumed.

## Nonzero modes

Use the same ceiling discrepancy argument as OffsetMean through J=ceil(L^(A+2)) harmonics. Only O(NY) pairs are present, so the truncation costs O(NY/J). For mode h the phase in turns is h√(P(k)(t+s)) for a fixed positive-slope affine P with P(k) comparable to N. After splitting endpoint pieces the bounded weights separate into a function of k and a function of t on an interval of k for each t. The weighted discrepancy estimate follows by splitting real weights into positive and negative parts and applying the positive measure Erdős–Turán inequality, including the ceiling value at integers.

Apply ShortOffset.gram in k. The diagonal costs O(NY) inside the Gram sum. Two columns with intersecting support have d=|t−t′|≪Y. For d>0 the derivative of their phase difference is

    h P′(k)(√(t+s)−√(t′+s))/(2√P(k)).

It is monotone with magnitude comparable to hd/N and less than 1/2 for sufficiently large N since JY/N tends to zero. The first derivative estimate gives O(N/(hd)) on the intersection interval. Indeed successive phase differences are monotone in the same range by integration. Divide the consecutive exponential differences by the corresponding exponential increment minus one and sum by parts. The reciprocal has size and total variation O(N/(hd)) by the cotangent identity. This retains cancellation before absolute values.

There are O(N) column pairs at each distance. Including the outer Cauchy factor, each mode is bounded by

    O(N√Y + N^(3/2) √(L/h)).

Summing with weights 1/h costs O(N√Y log(2J) + N^(3/2)√L), absorbed by NY/L^A in the stated range. This proves the hand estimate. The range and the logarithmic overhead are sufficient conditions, without a claim of optimality.

## Exact stress test

For H=24 these are the signed sums in the windows of greatest absolute combined correction, with ties resolved by earliest start. The length-one and square-root rows are diagnostics outside the claimed asymptotic range.

    N       length   first n    signed sum
    1024        1       1863          170
    1024       32       1970         1423
    1024      128       1829        −1404
    1024     1024       1025        −1740
    4096        1       7974          448
    4096       64       5692         6223
    4096      256       6971        −7602
    4096     4096       4097         2276

Lean and leanchecker on Nucleus verified the integer spacing, complex energy identity, Gram inequality, block summation and persistence implication. The short-interval argument and Python measurements are separate. No original bound, principal window, RH or GRH was used. No site is assigned to two contacts within a band. Different n are different instances.
