# Singleton parents at two scaled prime addresses

[Previous reduction](SiblingGap.md) · [Lean](SingletonGap.lean) · [Nucleus replay](SingletonGap.log) · [Reproduction](singleton205.py) · [Data](singleton205.csv)

## Source audit

The exponent 3/5 in the previous round stands. [Heath-Brown, The Differences Between Consecutive Primes V, Theorem 1](https://arxiv.org/pdf/1906.09555#page=1) bounds the sum of full gaps starting at primes t≤X with nextprime(t)−t≥√t by O_ε(X^(3/5+ε)). The 3/4 exponent occurs in the historical introduction. See the [journal article](https://doi.org/10.1093/imrn/rnz295). The estimate is averaged. No pointwise gap estimate is used.

## A disjoint supply of opposite singleton signs

Use h=ceil(cuberoot n), H=h² and T=floor(√3 n). Take any disjoint integer intervals I=(a,a+L] in (n,T] with √(1540n) ≤ L < H, for n sufficiently large. In particular these may be completed short runs determined by the actual walk. There is an absolute c>0 such that, outside intervals of total hit charge O_ε(n^(23/30+ε)), every such I contains at least c L²/n disjoint pairs of the form

    x = 35 b p,    y = 385 b q,

with p,q primes larger than both small cofactors. Here charge means H per interval. Each endpoint has a composite least-prime parent and that parent occurs just once in I by [ParentMix.spacing](ParentMix.md). This is a supply result for one portion of the singleton population. It gives no gain for the hit count on the other intervals or on shorter lengths.

### Proof by scales

Choose the unique largest power of two D ≤ L²/(1540n). In this class put W=√(1540nD), so W≤L<√2 W. Use all squarefree b≤D coprime to 2310. Their count M is ≫ D. Indeed counting complete periods gives at least (480/2310)D−480 candidates before removing square multiples. The latter cost at most D times the sum of 1/k² over k≥13, at most D/12. For the finitely many smaller D, b=1 suffices after reducing the constant.

For each d=35b or 385b seek a prime in (a/d,(a+L)/d]. Since D≤H²/(1540n)=O(n^(1/3)), eventually n/(385D)>385D. All candidate primes therefore exceed 385D. A successful b has both sites. Choose just the first prime at each address. Unique large prime factorization and the distinguishing factor 11 ensure distinct endpoints both within and between pairs. Intervals do not share endpoints. The primes p,q are distinct since the band ratio is below 11. Both x and y have least prime 5. Their signs are −μ(b) and +μ(b) and their parents are 7bp and 77bq. A multiplier is an address, never an extra physical matching endpoint.

Fix d. If its site is absent, the entire interval lies in a single scaled gap (dt,d nextprime(t)] with t≤T/d. This includes a prime exactly at the open left boundary. A prime at the closed right boundary would give a site. Since L≥2√(nd) and d√t≤3^(1/4)√(nd), this gap qualifies for the large-gap theorem. Disjoint failed intervals in one gap cost at most its scaled length, including at the two band boundaries. Therefore their total length is

    ≪_ε d (T/d)^(3/5+ε) ≪_ε n^(3/5+ε) D^(2/5).

A failed b misses at least one of its two addresses. Sum the preceding bound over both addresses and M choices. Each interval with fewer than M/2 successes costs at least MW/2 in this incidence sum. Dividing by M is essential. A union bound for even one missing b would lose that factor. Thus the number of deficient intervals at this scale is

    ≪_ε n^(3/5+ε) D^(2/5) / W = O_ε(n^(1/10+ε) D^(−1/10)).

The dyadic sum converges. Multiplying by H gives 23/30+ε. Otherwise M/2 ≫ D > L²/(3080n) up to the absolute density constant, as required. Only incidences are averaged. The actual matching selects distinct physical sites once. Do not add these matches to another assignment of the same population.

### Fourier reading and exact limitation

At s=1/3 the pen z(t)=μ(t)exp(π i s t) on these sites reads (2 Re z, 2 Im z/√3)=(μ, μχ₃). Opposite real signs cancel. Since 35≡−1 and 385≡1 modulo 6, the imaginary coordinate cancels exactly when p+q≡0 modulo 6. Otherwise the pair leaves ±2 in that normalized coordinate.

Writing S=B−P+U as before, deleting any k such pairs from the already fixed run gives the same signed sum, since U loses k positives and k negatives. This makes the distinction precise: matching can remove support without reducing the original hit energy. Recomputing stopping times after deletions would be another problem. The remaining analytic task is to control the imbalance of the unpaired sites in their original order, including lengths below √(1540n). No principal window estimate, RH, GRH or assumed cancellation enters the supply proof.

## Checks

Lean and leanchecker on Nucleus verified nine finite statements. missing gives a length comparison. deficit and sparse check the finite incidence accounting, using G equal to the failed length for a multiplier (or a larger bound), and a per-multiplier column budget. uniqueLarge and separate check address uniqueness. sign, unchanged, channels and phaseLock check the scalar identities. The prime-gap transfer, density estimate, interval construction and asymptotic argument are hand proofs. No formal proof of the external analytic theorem is claimed.

Run sibling204.py to generate sibling204.csv or use the committed file, then run python singleton205.py with SymPy, redirecting stdout to singleton205.csv. Zero in x or y denotes an absent site. The 19 actual short runs all had D=0, below the theorem threshold. A separate b=1 probe succeeded in 13, with 5 full cancellations and 8 nonzero imaginary remainders. The same sites may recur at different cutoffs. Sage 10.9 independently checked four pairs at 64000 and 8000000. The nine prescribed intervals of length h²−1 at n=10^12, 10^15 and 10^18 are arithmetic test windows, not observed runs. They produced 354 distinct pairs across the tests, 173 with complete cancellation and 181 retaining an imaginary component. Neither sample proves the asymptotic statement.

Next test the imbalance of the unpaired sites under a signed measurement that is sensitive to original stopping order, while retaining the short lengths for which this argument provides no supply.
