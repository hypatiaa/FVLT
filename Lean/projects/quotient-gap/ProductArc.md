# A logarithmic band of product rotations

Hand proof for review. This gives a sufficient, quantitatively priced test for a fixed power saving on the full ordered sum. The required estimate on the band is open. A wider family of tests is equivalent to fixed power cancellation of ordinary Möbius prefixes.

Let a,b lie in (n,√3 n] with both coprime to six. Write K(u)=1+1{3/2<u≤2}. Put

    θ(u) = (log u − (log 3)/2)/(4 log 3),     z(u)=exp(iθ(u)),
    W_k = Σ μ(a)μ(b) K(ab/n²) z(ab/n²)^k.

Thus W₀ is exactly the original strip sum. These are product rotations with one fixed normalization, not the earlier conductor index. We have |θ|≤1/8 and |1−z|≤1/8. All expansions reweight the original ordered pairs. There is no use of matching capacity, nor any assertion of disjoint matches.

## A test using only m through 2m

For every positive integer m,

    |W₀| ≤ 9^m max_{m≤k≤2m}|W_k| + 2 n² 2^(−m).                 (1)

Indeed form the polynomial

    P(z)=Σ_{j=m}^{2m} binom(2m,j) z^j (1−z)^(2m−j).

It has degrees m through 2m and coefficient absolute sum at most Σ binom(2m,j)2^(2m−j)=9^m with the sum extended to all j. The omitted terms of the binomial expansion of 1 have modulus in total at most 4^m 8^(−m) on our arc. There are at most n² pairs. This proves (1).

For example, given 0<d<1 take m=ceil(d log n / log 18). A bound O(n^(2−d)) throughout that band would give

    W₀ = O(n^(2−d log 2/log 18)).

No control at k=0 or bounded k is used. The stronger small-band requirement is a sufficient condition only. The amplification 9^m matters. A subpower gain fed into this inequality does not produce a fixed exponent. In particular (1) concerns the size of the actual rotated sums, not merely how many frequencies there are.

## How strong is a wider rotation estimate?

The following two existence statements are equivalent.

* For some 0<κ<1 and d>0, |W_k| ≪ n^(2−d) for every integer ceil(sqrt(log n)) ≤ k ≤ floor(n^κ) and all large n.
* For some e>0, |Σ_{a≤x} μ(a)| ≪ x^(1−e).

For the forward implication decrease d to below 1. Apply the polynomial above with m=ceil(d log n / log 18) to z^k for 0≤k<ceil(sqrt(log n)), meaning multiply z^k by P(z). Its degrees lie inside the available band eventually. Thus every |k|≤floor(n^κ) has a common power saving d'=d log 2/log 18, using conjugation for negative k.

On the angle circle extend 1/K as the periodic step function equal to 1 except on the indicated strip arc where it is 1/2. Its Fourier coefficients to degree H=floor(n^κ) have absolute sum O(log(2H)) by direct integration. Use its Fejér mean of degree H. Outside angle distance τ=H^(−1/2) of the two jumps the uniform error is O(1/(Hτ)), by integrating the normalized kernel bounded by O(1/(Hθ²)) for 0<|θ|≤π. Everywhere the error is bounded by 1. In each row the exceptional angles contain O(nτ+1) integers b since dθ/db=1/(4b log 3). This includes exact jump points. Multiplying back by K and summing gives

    |Σ_{n<a≤√3 n, (a,6)=1} μ(a)|²
        ≪ n^(2−d') log(2H) + n² H^(−1/2) + n.

The square retains a power saving. For a real upper cutoff x choose n=floor(x/√3). At most two upper terms change. Iterate down the geometric sequence to bound the restricted prefix with some exponent 1−e in (0,1). To remove the restriction, split off the factors 1,2,3,6 on squarefree integers and combine the four restricted prefixes with signs +,−,−,+.

Conversely suppose the ordinary prefix estimate holds with 0<e<1. The restricted prefix is the sum of ordinary prefixes at x/(2^i 3^j) over i,j≥0 by convolution, bounded by O(x^(1−e)) by two geometric series. For low k, partial summation on each of the at most three constant pieces in each row gives O((1+k)n^(2−e)) after summing rows. This directly covers every κ<e. **For a prescribed larger κ this last estimate alone is insufficient.**


Take κ=e/2 and d=e/2 to finish. Thus widening the band to a polynomial range with some positive exponent already demands an ordinary arithmetic breakthrough. This does not prove a converse from W₀ alone. No principal window, original estimate, RH or GRH is used. The logarithmic band in (1) is the narrower target.
