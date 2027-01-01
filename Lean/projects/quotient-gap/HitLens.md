# Two height phases and a low-frequency test for actual resets

[HitStarts](HitStarts.md) · [HitGrid](HitGrid.md) · [Lean](HitLens.lean) · [Nucleus replay](HitLens.log) · [Python](lens227.py) · [CSV](lens227.csv)

**Independent deterministic reduction, by hand with supporting Lean identities.** A two-sided test counts the actual resets exactly. After averaging overlapping measurements in a specified direction, the count stays within absolute factors. Keeping only O((N/h) log h) frequency entries across all scales costs O((N+1)/h) in hit energy. The remaining signed low-frequency upper estimate is equivalent to the open hit bound. There is no new exponent for the full arithmetic sum.

## What the height phase measures

Let f on steps 1 through N have values in {−1,0,1}. For the arithmetic take μ restricted to sites coprime to six on (X, floor(√3 X)], in the original order, N=floor(√3 X)−X, h=ceil(cuberoot X). Assume h≥4. Write S(t) for the prefix through t, including S(0)=0. Keep every time a with h dividing S(a), even consecutive visits. Mark it with

    χ(a) = exp(π i S(a)/h) = (−1)^(S(a)/h).

This is the FVLT pen at s=1/h on the accumulated signed height. At s=2/h all retained marks would be 1. The extra bit of height modulo 2h distinguishes consecutive different levels. It does not by itself record the direction of a crossing.

For consecutive visits a<b the heights agree or differ by ±h by the step bound. Different heights occur exactly once per completed reset. Indeed visits to the last reset level leave the walk's reference unchanged, and the first different level is the next reset. This includes the first run and excludes the unfinished tail. The crossing gap l=b−a is at least h, and can be shorter than the reset run because idle returns are removed. The intervals of steps (a,b] are disjoint. A visit at a boundary is a reference, never a second step allocation. If N<h there is no hit.

## Two windows at each dyadic scale

For cuts t=0,...,N let a be the last visit ≤t and b the first visit >t. Use only the left history for a and the right history for b. A missing visit gives zero on its side. At dyadic integer r≥1 use two pairs (A,B) with coefficients c:

    (r,3r), c=2      and      (2r,4r), c=1.

For σ=±1 let Lσ(t) indicate A≤t−a<B and χ(a)=σ. Let Rσ(t) indicate A<b−t≤B and χ(b)=σ. The opposite half-open conventions matter. Sum Lσ(t) R_{−σ}(t) over both σ and t, multiply by c/(4r) and sum the two pairs and all r.

At fixed crossing gap l each window pair contributes the integer count

    F(l,A,B) = max(0,min(B,l−A)−max(A,l−B)).

This counts i=t−a with A≤i<B and A<l−i≤B. Returns give zero. Put W(l,r)=2F(l,r,3r)+F(l,2r,4r), U(l,r)=min(2r,max(0,l−2r)). Directly

    W(l,r) + U(l,2r) = 2U(l,r).

Divide by 4r and telescope. Since l≥4, U(l,1)/2=1, and for 2r≥l the ramp vanishes. Each crossing therefore has total weight exactly one, on at most two nonzero scales. The full statistic equals p(h). Unlike the unanchored excursion test in HitStarts, returns between the same two height marks cannot create a false hit.

## Averaging without bridging a return

Use only h/8≤r≤N/2. Set k=ceil(log₂ h), m=1+floor(r/(4k)). Extend both fields by zero. Replace Lσ(t) by the average of Lσ(t+u), Rσ(t) by the average of Rσ(t−v), where u and v each sum k integers from 0 to m−1. Take the uniform product of the finite averaging lists. No probabilistic hypothesis on f enters. Write V for the resulting weighted product sum.

For every choice s=u+v≤r/2. If the product contributes then

    a ≤ t−v ≤ t+u < b.

The two no-visit intervals overlap, so these are still consecutive visits. Conversely for a fixed gap the new count is F(l+s,A,B) by setting i=t+u−a. Indeed i≥A and l+s−i>A force both shifted cuts to stay inside this gap. Reversing the two shifts need not preserve this fact.

For each shift the normalized weight is at most one and vanishes unless 3r<2l and l<8r. At most three dyadic scales qualify, all with r>h/8. The upper cutoff r≤N/2 can only decrease the upper bound. For a lower bound choose a dyadic r with 3r≤l<6r, which belongs to the retained range. On this scale W(l+s,r)≥3r/2 for every shift. Hence

    3p(h)/8 ≤ V ≤ 3p(h).

All these counts are measurements of the same gaps. There is no separate matching budget for different scales, signs, shifts or cuts.

## Fourier algorithm and absolute tail

Use a common transform length M, the smallest power of two ≥2(N+1). With normalized turns ν=j/M represented in [−1/2,1/2), use the unnormalized forward transform with exp(−2π i νt). This is the pen in the time coordinate with s=−2ν. Let

    K(ν) = (1/m) Σ_{d=0}^{m−1} exp(−2π i νd).

The contribution of each pair and sign to V is

    c/(4rM) Σ_ν Re[ conjugate(DFT(Lσ)) DFT(R_{−σ}) K(ν)^(2k) ].

Both shifts give the same sign in this product because the left spectrum is conjugated. Replacing the complex power by its magnitude changes the measurement. Padding avoids wrap since u+v≤r/2≤N/4. This identity follows by expanding and using finite character orthogonality.

Define Z by retaining only m|ν|<1 at each scale, **including zero**. Outside, the geometric progression bound gives |K|≤1/(2m|ν|)≤1/2 using |sin(πν)|≥2|ν|. Hence |K|^(2k)≤h^(−2). Cauchy and Parseval bound the unweighted absolute product sum divided by M by N+1 per pair and sign. Summing the six coefficient units gives

    |V−Z| ≤ Σ_r 3(N+1)/(2r h²) ≤ 24(N+1)/h³.

Here Σ 1/r≤16/h. The retained frequency count per scale is at most 1+2M/m≤1+8Mk/r. Thus across all scales it is O((N/h) log h) when N≥h, including a constant number of field pairs. This is a count of retained entries, not a claim of sublinear computation of the prefix walk. The nonlinear last and next visit fields encode arithmetic information. Their low frequencies are not low frequencies of raw μ.

    3p(h)h² ≤ 8Zh² + 192(N+1)/h,
    Zh² ≤ 3p(h)h² + 24(N+1)/h.

For the arithmetic this makes Zh²=O(X) equivalent to the hit target in both directions. The discarded part costs O(X^(2/3)) independently. This is an improvement in representation and a power bound for the discarded part only. Neither the original bound, principal window, RH nor GRH is used. The short-interval transfer in HitStarts bounds raw progressions and cannot simply be applied to these history-dependent fields. The later W estimate remains open.

## Why keep signed interference

Take dyadic h≥4 and r=h. Repeat a loop of length 4r consisting of +1, zeros and −1, q times at zero. Climb h unit steps once, then repeat q loops at level h. There is one crossing. At (r,3r) each loop supplies 2r left and 2r right flags of its own sign. The corresponding two opposite-sign zero modes alone contribute at least 4q²r/M, of order q for N=8qr+h. All other zero modes are nonnegative. For q=h² the allowed N/h² is only of order h. Thus an independent zero-mode budget fails even with one hit. The nonzero retained modes must supply a large negative correction in this example. This is a bounded-walk control only.

## Verification and next test

Lean checks interval counting, the dyadic partition for a gap, shift geometry, the sign algebra, scale margins, scalar attenuation, geometric and aggregate error bounds and both energy inequalities. The correspondence with visits, Fourier expansion, Parseval estimate and growth analysis are hand arguments. No gain from Möbius signs is assumed.

Run python lens227.py > lens227.csv with NumPy. The script checks gap lengths 4 through 4096, compares independent reset and field counts, averages shift multiplicities with exact integer convolution and rational arithmetic, and compares with floating FFT sums. The unfilteredVisits column ignores the two signs before smoothing. The absolute error column includes roundoff. At X=64000 the actual count is 6, unfiltered 82.875, V≈6.377936. The oscillator gives 182 unfiltered and zero hits. The twoLevels control uses the next dyadic r≥h and a shortened synthetic walk. Its single crossing gives zero frequency ≈53.659454 and other retained frequencies ≈−52.659454. Controls do not prove arithmetic cancellation.

Next test the centered opposite-sign covariance against its zero mode, retaining the signed sum. In particular compare forced compensation from separated level blocks with the changing levels of the actual walk before treating a small residual as an arithmetic advantage.
