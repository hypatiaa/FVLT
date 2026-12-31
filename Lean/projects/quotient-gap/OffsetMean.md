# Do the weighted readings cancel on average?

[Finite Lean lemmas](OffsetMean.lean) · [Nucleus replay](OffsetMean.log) · [Exact checks](offset159.py) · [Contact classification](ContactMean.md) · [Raw cutoffs](RawCut.md)

## Claim (hand argument)

Let f(m)=μ(m)1_{gcd(m,6)=1} on the positive integers, zero elsewhere. Use its restriction to n<m≤√3 n and write F_n(t) for that restriction's prefix through t. For a positive integer width H fixed throughout N<n≤2N, put

    R_n(t) = F_n(t) − F_n(t−(t mod H)).

At each raw cutoff t add f(b) if floor(2n²/b)=t and subtract f(a) if floor(3n²/(2a))=t, using only band sites with nonzero f. Denote the resulting coefficient by c(n,t). Each boundary is injective on those sites. Split c into shared and lone readings according to whether both sites occur or just one. For either part separately let E_H(n)=Σ_t c(n,t) R_n(t). For any fixed A>0,

    |Σ_{N<n≤2N} E_H(n)| ≪_A H N² / log^A N.

Thus for H up to any fixed power of log N the signed average correction is o(N). The implicit constant is independent of H. The same estimate permits any extra bounded weight of modulus at most one depending on t alone, including a mask or Fourier phase on a chosen conductor. Taking differences compares successive fixed grids. Different grids do not supply independent endpoint budgets.

This result concerns the signed sum over n. There is no absolute value inside that average. The coarse form, including total mass squared, remains uncontrolled at linear scale. Neither the original bound, the principal window, RH nor GRH is assumed. An arbitrary filtered survivor input would need its own arithmetic estimate.

## Retain the magnitude

For each i from 0 to H−1 the offset weight is f(t−i)1_{i<t mod H}. The remaining mask requires n<t−i≤√3 n. For fixed i,t this is an interval of n. The finite rearrangement in OffsetMean reduces the assertion to the following stronger bound for arbitrary intervals J_t inside (N,2N]:

    Σ_{t ≍ N} |Σ_{n∈J_t} c(n,t)| ≪_A N² / log^A N.                 (1)

The product sites and raw cutoffs are all comparable to N. In particular no small-t range occurs. Dualize the absolute values with weights β(t) bounded by one. It suffices to treat each full boundary and the shared part. Subtracting the latter gives the lone part.

## Exact windows

For one boundary use site a and T=3 or 4. The interval of possible n before clipping is

    [√(2at/T), √(2a(t+1)/T)).

For a shared pair write a=18k+u, b=24k+v in one of the four families of ContactMean. Use the window

    [√(max(4a,3b)t/6), √(min(4a,3b)(t+1)/6)).

The order of 4a and 3b is fixed in each family. The coefficients α(k) are the unit-restricted μ for one boundary (index k=a), or μ(b)μ²(a)−μ(a)μ²(b) for a shared family. Intersect with J_t written with integer half-open endpoints and the band conditions [a/√3,a), also [b/√3,b) when present. Count integers by the difference of ceilings for a nonempty interval, and zero otherwise.

For fixed t, work on k comparable to N. Partition into O(1) intervals by the order of the endpoint functions. Each is affine or the square root of an affine expression in k. Pairwise comparisons have at most two crossing points unless identical. The unclipped length where positive is O(1) since its two squared endpoints differ by O(N) and their sum of roots is comparable to N. Clipping can only reduce length.

## Smooth part and clipping

The length of the intersection as a function of k has total variation O(1) for every t. On each piece its derivative is a difference of constants or inverse square roots with constant coefficients, with at most one zero unless identically zero. The length bound therefore suffices.

For every interval in k, Σ α(k) ≪_A N/log^A N. For a single boundary use [Davenport's uniform linear phase estimate, Green and Tao (1.3)](https://arxiv.org/pdf/math/0606087#page=2) with the period-six mask. For the shared terms expand the squarefree companion as Σ_{d²|a} μ(d) or its b analogue. Truncate at D=log^(A+2) N. The aggregate discarded cost is O(N/D+√N) by counting multiples of d² up to O(N). Each retained condition is empty or a progression in k, hence also a progression in the other affine coordinate. The normalized Fourier expansion of a single residue indicator has coefficient absolute sum one. Spend exponent 2A+5 in Davenport and sum over d. Partial summation now controls the length contribution.

A clipping endpoint depending only on t has a bounded ceiling correction, handled by the same interval bound. A clipping endpoint depending only on k, such as a/√3, can be active only if it lies inside the original narrow window. For each k there are O(1) such t, since inverting just the corresponding single floor at that endpoint gives at most two adjacent integers including ties. Their total rounding cost is O(N).

## Oscillatory part

The remaining ceiling corrections have argument √(L(k)(t+s)), with s=0 or 1 and L a positive affine function with fixed positive slope and size comparable to N. For each t restrict k to one of the intervals above. The sawtooth ceil(x)−x−1/2 has bounded variation on the circle, including its value at integers. Use the weighted Erdős–Turán inequality through J=ceil(log^(A+2) N) modes. For clarity, apply ordinary interval discrepancy to the positive and negative parts of real and imaginary weights separately, using layer cake or the positive-measure version. Each such part can be split into products of nonnegative factors in k and t by splitting α and β first. This costs O(N²/J) plus a constant times the sum of the following exponential bounds divided by the harmonic h.

For 1≤h≤J and arbitrary bounded separated weights, apply Cauchy–Schwarz in k to the bilinear sum with phase h√(L(k)(t+s)), in turns. Its square is bounded by O(N) times the sum over t,t′ of absolute k sums over intersections of their intervals. The diagonal inside costs O(N²). For d=|t−t′|>0 the phase difference has second derivative of magnitude comparable to hd/N². The classical second derivative estimate bounds the k sum by

    O(√(hd) + N/√(hd)).

There are O(N) pairs per d. Summation and a square root give O(N^(7/4) h^(1/4)) for the bilinear sum. This absorbs any fixed logarithmic loss. The ceiling corrections satisfy (1) after adding the length estimate. The argument also works for independently chosen J_t because each intersection used in Cauchy–Schwarz remains an interval on each piece.

## Exact reproduction

For H=24, the script compares direct clipped prefixes with offset accumulation and checks each shared window. The absolute column sums |E_H(n)| over n before cancellation.

    N       shared signed   shared absolute   lone signed   lone absolute
    128          −76               408               26           1280
    256           96              1712             −216           2736
    512           66              6458              102          12642
    1024        −162             17786            −1578          35014

Lean and leanchecker on Nucleus verified the two integer window identities, interval reversal, finite regrouping and conditional transfer. The analytic proof of (1), its application and the Python checks are separate. A pointwise proof must prevent large exceptional n and control the coarse part jointly with the correction. No endpoint is assigned to a second contact within a band. Summing over n is averaging distinct instances, not a disjoint matching across instances.
