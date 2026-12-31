# Thin progressions and absolute variation in the late splits

[Lean](ThinVK.lean) · [Nucleus replay](ThinVK.log) · [Analytic input](AnalyticPass.md) · [Signed blocks](StarLane.md)

## What counting already proves

For a ≥ 3 and a < b ≤ 2a, let w = b − a. A residue class modulo m has at most floor(w/m) + 1 sites in (a,b]. Each twisted reciprocal Möbius term has magnitude at most 1/(a+1), independently of frequency. Whenever

$$\lfloor w/m\rfloor(\log a)^k\le a,$$

the absolute residue sum multiplied by $(\log a)^k$ is at most $1+k!$. Indeed the first term of the count costs at most a in the numerator. The extra site costs at most $a\,k!$ by the exponential series. This includes every $m\ge(\log a)^k$ and also some smaller moduli on short intervals.

The definition Dense retains the remaining cases of [AnalyticPass.VK](AnalyticPass.lean), with the same order of quantifiers. Theorem equivalence proves both directions, increasing the multiplicative constant if necessary. This formalizes the elementary reduction suggested by [Lemma 3.2 and (3.1), p. 27](https://arxiv.org/pdf/2411.05770v2#page=27). It does not establish the remaining dense estimate, which still includes modulus one.

## An absolute bound without the analytic input

For $q_j=6\cdot 2^j$ and any finite set J of indices at least j, at every real frequency and for each lane separately,

$$\sum_{k\in J}|\mathrm{splitCost}_k|
\le \frac{(b-a)(1+\lfloor(b-a-1)/q_j\rfloor)}{(a+1)^2}
\le \frac1{q_j}+\frac1{a+1}.$$

Here b > a. The first bound assigns each ordered pair to at most one separation depth. Such a pair must already agree modulo $q_j$. Sum its absolute cost over this one initial set of pairs. The second bound uses the dyadic interval restriction. The result does not require contiguous J, VK or any sign hypotheses. It does allow the same site in distinct pairs, with the row multiplicity included in the cost.

On (900,1800] at j = 7, the initial modulus is 768. At most two sites occupy each row, so any selection of these late costs sums to at most 1800/811801. Only depth 7 can actually separate a pair here, since 1536 exceeds the width. The general theorem permits many nonzero depths for larger widths.

The argument does not control early splits at square-root scale or prove the pointwise bound for W(g). No original bound, principal window, RH or GRH enters the proofs.
