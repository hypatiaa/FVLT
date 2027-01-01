# Two prime actions and disjoint local pairing

[Lean](PrimePair.lean) · [Nucleus replay](PrimePair.log) · [sieve](action202.py) · [run table](action202.csv) · [previous walk](PrimeWalk.md)

Use f(x) = μ(x) on integers coprime to 6, zero otherwise. Walk in integer order on (n, floor(√3 n)] with h = ceil(n^(1/3)), resetting after each first hit of ±h. Write p for completed runs. Include the unfinished tail in the partition.

## Which interaction is measured?

Put z(x) = f(x) exp(π i x/3). In coordinates (2 Re z, 2 Im z / √3) the reading is (f, χ₃ f). At a fresh prime q the two actions are (−f,−χ₃ f) for q ≡ 1 and (−f,+χ₃ f) for q ≡ 5 modulo 6. A single parent's a and b selected children of the respective classes contribute squared readings (a+b)² and (a−b)² for an occupied parent. Their difference is 4ab. Opposite directions remove imaginary amplitude while the real terms reinforce. Parent and child cannot both be in this band. A local model that freely assigns signs outside the band need not satisfy the full Möbius recursion.

For completed run j split its sum into A and B by the residue of one selected prime per occupied site. Then

    p h² = Σ (A² + B²) + Σ 2AB.

The two sums on the right depend on the selection. At n = 8,000,000 the 32 completed runs give the following exact totals.

| Split | Σ (A²+B²) | Σ 2AB | sum |
|---|---:|---:|---:|
| least prime | 2,644,606 | −1,364,606 | 1,280,000 |
| greatest prime | 916,020 | 363,980 | 1,280,000 |
| site residue itself | 1,373,996 | −93,996 | 1,280,000 |

The third row measures a different, intrinsic partition. The first two are alternative measurements on the same walk. Never add their capacities.

## Local pairing theorem (hand proof with a checked finite transfer)

All but o(n) occupied sites can be paired with opposite signs in the same run, with the same least prime q, same site residue modulo 6 and separation less than floor(n^(3/10)). Each site occurs at most once. This is an aggregate asymptotic statement, without a rate uniform in q or a guarantee for any individual run.

Cut additionally every L = floor(n^(3/10)) integers from n. The number K of cuts is at most p + n/L, with p ≤ n/h by disjointness. For each fixed prime q ≥ 5 and r = 1 or 5 take g = f restricted to sites with least prime q and residue r. On each resulting piece I choose w equal to the sign of the sum of g there, extending the final value past the right end. PrimePair.average gives for J = floor(n^(1/4))

    Σ_I |Σ_I g| ≤ (1/J) Σ_{n<i≤floor(√3 n)} |Σ_{0≤d<J} g(i+d)| + 2J(1+K).

Indeed the tally at shift zero is the left side. Each unit shift costs at most two boundary terms plus two per cut. The second term is o(n). No endpoint is reassigned by the averaging argument.

For the first term apply [K. Ramachandra, Some problems of analytic number theory, pp. 315–316, (8)–(11) and Remark 5](https://matwbn.icm.edu.pl/ksiazki/aa/aa31/aa3142.pdf#page=2) twice. For ψ trivial of conductor one or χ₃, the Dirichlet series of the least-q restriction of f times ψ is

    −ψ(q) q^(−s) L(s,ψ)^(−1) ∏_{prime t≤q} (1−ψ(t)t^(−s))^(−1).

Indeed x=q m with m free of primes ≤q on the nonzero support. The finite factors including the monomial have bounded coefficients and converge absolutely for Re s > 0 for fixed q. The reciprocal zeta factor vanishes at 1 and L(1,χ₃)>0 by pairing 1/(3k+1) with −1/(3k+2). Hence no small contour main term. Half the sum or difference gives g. As in [PrimeWalk](PrimeWalk.md), with ε=1/48 integrate on [n,2n] using the unit cells [i−1,i). The sum of squared windows is

    ≪_q n (J² exp(−(log n)^(1/6)) + n^(3/8)) = o_q(n J²).

Cauchy gives o_q(n) after division by J in the first term. Only a short interval mean square is used. No principal window cancellation, original bound, RH or GRH is assumed.

Inside every (piece,q,r) cell pair the kth positive with the kth negative up to the smaller count. Both coordinates cancel. PrimePair.leftover gives exactly the absolute signed sum left over. For fixed Q sum the preceding estimates for q ≤ Q. The remaining sites avoid all primes ≤ Q, so by counting complete periods their number divided by n has limsup at most ∏_{t≤Q, prime}(1−1/t). This tends to zero since the reciprocal product dominates the harmonic sum through Q. Take n to infinity first, then Q. The cells are disjoint and this proves the claim.

## Distance to the target

On the 1,760,820 occupied completed-run sites at n = 8,000,000, grouping by least prime and site residue leaves 723,164 unmatched. Adding the distance blocks leaves 1,483,400 unmatched. Grouping more loosely by least-prime residue and site residue leaves 358,666. These are separate experiments. Run python action202.py with NumPy and redirect stdout to action202.csv. The end column gives the last occupied site for nonempty pieces.

Each completed run still leaves at least h unmatched. Even a perfect within-run pairing down to that minimum leaves p h. The target requires p h = O(n/h), substantially smaller than o(n). The next quantitative question is whether the residual signed sums of different parent families compensate at the stopping times. The local pairing result supplies no power saving for the hit count beyond the earlier estimate.

Lean checks the bounded shift and averaging inequalities for arbitrary cuts, the leftover identity and the sibling square identity. The analytic transfer, sieve limit and matching construction above are hand arguments. The finite table is a computation. Uniform linear hit energy remains open.
