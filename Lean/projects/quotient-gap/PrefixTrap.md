# A small prefix bill can coexist with a large strip

[Finite Lean lemmas](PrefixTrap.lean) · [Nucleus replay](PrefixTrap.log) · [Numerical illustration](trap195.py) · [Exact shift](EdgeShift.md) · [Strip kernel](SparseTone.md) · [Prime controls](PrimeTrace.md) · [Multiplication identity](SignedPair182.md)

**Obstruction by hand, for review.** Fix any finite set S of primes above 3 and any fixed integer k≥1. There exists a single real sequence g with the following properties simultaneously.

* Its support is exactly the squarefree positive integers coprime to six. On that support g is ±1 and agrees with μ whenever Ω≤k. In particular every supported prime has sign −1.
* For every p in S and every positive integer x prime to p, g(px)=−g(x).
* Write r=√3, q=2/r, c=√2, F(t)=sum of g through t, M(t)=F(rt)−F(t), P(t)=F(rt)−F(qt). Uniformly for t≥1, cM−P=O(√t), hence B=2M²−P²=O(t^(3/2)).
* For every δ>0, W(g;n) fails to be O(n^(2−δ)) on the positive integers. Here W is the unnormalized ordered sum of g(x)g(y) on n<x,y≤rn with weight 1+1{3n²<2xy≤4n²}. Even F(t)=O(t exp(−b(log t)^(2/3))) for some b>0.

The sequence depends on S,k. This does **not** apply to the true W₀ with g=μ restricted to integers prime to six. The control drops the full simultaneous multiplication law. No matching or endpoint credits occur. It rules out a power saving from the listed data alone, even with the stronger linear relation between the prefixes.

## 1. Frequencies missed by the prefix test

Put D(s)=(c−1)r^s+q^s−c. Choose zeros s_j=σ_j+iT_j of D with 0.9<σ_j strictly increasing to 1 from below, T₁>20 and T_(j+1)>10T_j. Here is an existence proof. At any real σ sufficiently close to 1 the three lengths (c−1)r^σ, q^σ and c satisfy strict triangle inequalities (at 1 they are about 0.7174, 1.1547 and 1.4142). Thus phases u,v of modulus one, noncollinear, make (c−1)u r^σ+v q^σ=c. The corresponding twisted exponential polynomial has a simple zero there by noncollinearity. Since log q/log r is irrational by unique factorization, arbitrarily large vertical translates of D approximate this polynomial uniformly on compact sets. Indeed fix the first phase exactly and use density of the irrational rotation for the second. On an arbitrarily small disk around σ with boundary free of zeros, Rouché gives a translated zero. Choose successive disks inside (0.9,1) in real part, tending to 1, and translates sufficiently high.

For the continuous prefix t^s the linear factor cM−P equals t^s D(s). By contrast its derivative s t^(s−1) contributes a self-pair in the full continuous W with coefficient

    C(s)=2(r^s−1)²−(r^s−q^s)²
        +(q^(2s)−1)[(a s−1)exp(a s)+1],   a=log(3/2).

Indeed the lower triangle in log coordinates gives s² integral from 0 to a of w exp(sw) dw. The upper triangle is its q-dilate by EdgeShift. The two squares vanish in combination at D(s)=0. The last product survives since |q^(2s)|>1 and |(a s−1)exp(a s)|>2 at these heights. This is a direct test of the two-boundary kernel used in the earlier contour approach. It requires no claims about zeta zeros.

## 2. One sequence on the correct support

Let d₀ be the product of primes in S (empty product one). First construct signs u(y) on the squarefree y coprime to 6d₀, zero elsewhere. Call these sites eligible. All estimates here can depend on S,k. Their count on (v,w] in [0,X] is ρ(w−v)+O(√X) with ρ>0. The same estimate with the appropriate density holds after prescribing divisibility by any fixed finite list of additional primes. To see this, partition into residues modulo the product of the squares of all specified primes including those dividing 6d₀, removing the forbidden residues. Sieve remaining square divisors by summing μ(m) over m² dividing the integer and m coprime to the modulus. Each progression count has bounded error per m≤√X and the tail of the main term is O(√X). Thus conditional on eligibility the divisibility tests for the extra primes are independent with probabilities 1/(p+1) in the density calculation.

Choose a finite list of extra primes so that the density of eligible numbers divisible by at most k of them is below ρ/4. Indeed the conditional mean of the count tends to infinity by divergence of the prime reciprocal sum, and its variance is at most the mean. Force u(y)=μ(y) on that exceptional set, which includes every eligible y with Ω(y)≤k. The other eligible sites are free.

Use the real target

    G(t) = sum_j b_j (t^s_j + t^conj(s_j)),   t≥1,
    b_j = ε 2^(−j) exp(−1/(1−σ_j)²)/(1+|s_j|)².

Take ε>0 small enough that |G'|≤ρ/8. Extend constantly on [0,1]. At a free site choose the sign minimizing the absolute cumulative discrepancy from G at that integer. To verify tracking, let d_m be the absolute discrepancy after m. At a free site it is at most max(1,d_(m−1)+ρ/8−1), by taking the sign opposite the current error after accounting for the target increment. At a forced site use d_(m−1)+ρ/8+1, elsewhere d_(m−1)+ρ/8. Thus d_m is at most max(1,|G(0)|) plus the largest nonnegative suffix sum of costs ρ/8 + forced indicator − free indicator. On every interval through X these sums are at most −3ρ/8 times its length plus O(√X) by the two counts above. Hence the cumulative sum tracks G to O(√t), including real endpoints by bounded derivative.

On the desired support write x=dy uniquely with d dividing d₀ and y eligible. Set g(x)=μ(d)u(y), and set g=0 elsewhere. This gives the asserted signs and flips. Consequently

    F(t)=H(t)+O(√t),    H(t)=sum_j h_j t^s_j + conjugate terms,
    h_j=b_j product over p in S of (1−p^(−s_j)) ≠ 0.

Sum G(t/d) with coefficients μ(d) for t≥d₀ and enlarge the error on bounded scales. H has bounded derivative on [1,∞). The exponential prefix bound follows by minimizing y log t + 1/y² over y>0. Every term of H kills cM−P, proving the stated prefix bounds.

## 3. Why the full sum has no fixed saving

Replace each discrete measure by H'(x)dx in turn. For fixed other coordinate the kernel selects the band and one intersected interval. Each replacement has error O(√n) per row by the prefix estimate, and the other measure has total variation O(n). Thus the error is O(n^(3/2)), uniformly at real scales. Changing n by at most one costs O(n) in the discrete sum as in EdgeShift.

Write I(n) for the resulting continuous form. Include conjugates in the index set. Scaling to the fixed square gives

    I(n) = sum over j,l of c_(j,l) n^(s_j+s_l),
    c_(j,l) = h_j h_l s_j s_l J(s_j,s_l),

where J(s,t) integrates u^(s−1)v^(t−1) against the full kernel on (1,r]². The coefficients are absolutely summable since J is bounded here and sum |h_j s_j| is finite. For Re z>2 integration against n^(−z−1) from 1 to infinity gives the sum of c_(j,l)/(z−s_j−s_l).

For each positive j, the horizontal strip |Im z−2T_j|<T_j/2 contains only the single denominator pole 2s_j. Indeed smaller frequencies sum to at most T_j/5, pairing T_j with a smaller one gives at most 1.1T_j, and larger frequencies either cancel exactly or have difference above 9T_j. The other terms converge normally there by the gap. The residue h_j² C(s_j) is nonzero. This local continuation avoids any issue of accumulation at imaginary part zero.

A fixed saving at integer scales would imply I(n)=O(n^(2−min(δ,1/2))) for all real n≥1. Its Mellin integral would then be holomorphic to the right of 2−min(δ,1/2), contradicting the pole in one of these strips by uniqueness of continuation. The same single-frequency argument for H shows F has no fixed power saving either.

## 4. The full inverse identity detects the control

One can choose all the s_j above with real part >0.98 and ζ(s_j) nonzero. For each fixed disk in step 1 take radius below 0.01. The phase approximation there works for a fixed open arc of second phases. Irrational rotation visits this arc with bounded gaps (cover the circle by its translates and use compactness). Thus each disk produces at least a constant times T distinct roots up to height T for all sufficiently large T, with constants depending on the disk. The vertical translates are separated by at least 2π/log r. In contrast N(0.98,T)=o(T) by [Bellotti, Theorem 1.1](https://arxiv.org/pdf/2311.05136#page=2), since 57.8875 times 0.02^(3/2) is below 1. Choose the roots successively, with the same lacunarity.

Let Z(s)=ζ(s)(1−2^(−s))(1−3^(−s)) and z(m)=1 if m is coprime to six and zero otherwise. For this choice even the signed summatory error of g * z − δ₁ fails every bound O(t^(1−η)), η>0. Indeed the Dirichlet series of g is s times the Mellin integral of F over [1,∞) with measure t^(−s−1)dt, initially for Re s>1. The O(√t) remainder is analytic after integration for Re s>1/2. The main terms give simple poles at s_j with residues s_j h_j, by locally uniform convergence away from the poles. Multiplication by Z and subtraction of 1 preserve these poles. Any such error bound would give a holomorphic continuation through some of them by partial summation, impossible. This argument also proves that the constructed g differs from the actual weights without any manual sign change.

For the actual weights this error is identically zero. Their linear prefix combination has Mellin transform D(s)/(s Z(s)) up to an entire correction from the lower limit, by scaling the prefix integral. Consequently a uniform power bound O(t^(1−η)) on that linear combination would require every zeta zero in Re s>max(1−η,0) to be a zero of D of at least its multiplicity. This is a necessary condition, with no assertion that either the bound or such aligned zeros exist. The density comparison excludes many artificial frequencies but cannot exclude every coincidence or bound the actual surviving strip.

## Scope and next test

The full convolution inverse identity uniquely determines the restricted μ. The test therefore leaves a precise distinction between any fixed collection of prime flips and the identity at all primes. The next test is to use the full inverse identity quantitatively on the surviving triangle frequencies. A bound for the prefix difference alone cannot supply it. No estimate from RH, GRH, the principal window or assumed cancellation enters.

Lean and leanchecker on Nucleus checked eight elementary lemmas about discrepancy steps, the prefix factorization and the surviving coefficient. The infinite construction, analytic continuation and application to the full strip are hand arguments. The script checks the coefficient formula numerically by an independent row integration for approximate roots. These are artificial frequencies, not zeta zeros.
