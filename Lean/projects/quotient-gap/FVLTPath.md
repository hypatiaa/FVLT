# FVLT Atlas path to the signed band estimate

**Open.** Can the actual Möbius signs keep the full ordered sum within a constant times the band scale, uniformly in that scale? The Farey lift identifies the contacts. The Fourier clock bounds a tail. Prime ownership moves the cancellation into a sum over cofactors. The missing step in each description is an independent estimate of the signed total that remains.

## Start with the same arithmetic in every view

For an integer $n\ge 1$ let $V$ contain all squarefree integers in $(n,\sqrt{3}\,n]$ coprime to six. Set $g(a)=\mu(a)$ on $V$ and zero elsewhere. Write

$$
K(t)=1+\mathbf{1}_{3n^2<2t\le 4n^2},
\qquad W(g)=\sum_{a,b\in V}g(a)g(b)K(ab).
$$

[AxisDepth](AxisDepth.md) recovers $4W(g)$ at zero. Its `boundIff` preserves the size question. We seek one constant $C$ such that $|W(g)|\le Cn$ for every $n$, without assuming this bound, a principal-window estimate, RH or GRH. A deletion rule changes the question unless the change back to the full population is controlled. [WeilMasks](WeilMasks.md) gives balanced restrictions of quadratic size.

The following sections are parallel readings of this sum. A link between readings does not assert a Lean dependency. The linked notes distinguish replayed lemmas, hand deductions and finite checks.

## Which contacts can interfere?

[FareyRank](FareyRank.md) tags each distinct ordered pair by its gcd and lifts the reduced denominators to a determinant-one edge. Successive sites in that path form a progression. For $h=b-a\ne0$, [ChainPhase](ChainPhase.md) gives the converse for a successor and reflection gives the predecessor. Thus the two possible extensions are precisely the occupied sites among $a-h$ and $b+h$.

Every extended edge has $6\mid h$. Isolated edges in the same residue class also lock at $s=2/3$. Instead measure the outer signed rows $L=g(a-h)$ and $R=g(b+h)$. After removing the left phase, the response is $L+R\exp(\pi i\,3hs)$. The readings at $2/3$ and $2/3+1/(3h)$ give $U=L+R$ and $D=L-R$. Then $E=(U^2+D^2)/2$ counts occupied extensions even when the signs cancel.

[ChainSplit](ChainSplit.md) keeps the original signed weight in every column. These are exact enumeration results.

| $n$ | Diagonal | Opposite classes, $E=0$ | Same class, $E=0$ | Terminal, $E=1$ | Interior, $E=2$ | $W$ |
|---:|---:|---:|---:|---:|---:|---:|
| 40 | 11 | 16 | 8 | −4 | 8 | 39 |
| 900 | 254 | 100 | 40 | −12 | −128 | 254 |
| 2000 | 562 | 32 | −302 | 10 | −50 | 252 |

At 900 the two extended columns cancel both isolated columns together. At 2000 both groups contribute negatively. The diagonal costs at most $2|V|$. The unresolved issue is the combined off-diagonal sum. For totals $A,B,C$ at extension counts $0,1,2$, both contrasts $A-C,B-C$ survive a common shift $t$, while the total changes by $3t$. ChainSplit exhibits this collision on actual rows.

**Endpoint accounting.** At fixed positive step, splitting ascending edges by the parity of $\lfloor a/h\rfloor$ gives two matchings. Pooling colors or steps can spend a site twice. Counting each ordered product once, reversing an edge, or reading a second frequency gives no extra capacity. A matching argument must enforce disjointness globally and bound everything left unpaid.

## What the ranked Fourier clock controls

[OrientedClock](OrientedClock.md) freezes a reflected rank grid of length $N=6q$. The strip depends on the **sum** of tick addresses. With $M=\sum g(a)$ and $G_k=\sum g(a)\exp(-2\pi i kJ(a)/N)$ the hand inversion gives

$$
W=\frac43M^2+\sum_{1\le k<N/2}w_k s_k\operatorname{Re}(G_k^2),
\qquad w_k=\frac{\sqrt3}{N}\cot(\pi k/N),
$$

where $s_k$ repeats $0,1,1,0,-1,-1$ starting at zero. Replacing the square by its modulus loses the sign. The mask bound and Parseval give an absolute high contribution at most $2\sum g(a)^2\le 2n$ for $k\ge q$ in this paired formula. Lean checks the finite tail implication and summation by parts.

**Open sufficient test.** Control $P_j=4M^2/(3w_1)+\sum_{k=1}^j s_k\operatorname{Re}(G_k^2)$ by $C n\sqrt j$ in absolute value simultaneously for $1\le j<q$. Abel summation would bound the low part including the mean. The weighted low sum could be small even if individual prefixes exceed this test.

[IsolatedClock](IsolatedClock.md) explains why local opposition cannot supply the estimate automatically. On $(n,9n/8]\times(13n/8,\sqrt3\,n]$ all contacts are isolated and $K=2$. For signed marginal sums $x,y$, the mean contributes $4xy/3$ and all nonconstant conductors together contribute $2xy/3$ in one direction. A global proof may still exploit the complement.

## What prime ownership controls

[WeilMasks](WeilMasks.md) checks the proposed finite crossing test. Optimizing both signs at gain $1/n$ already recovers the desired size bound with the stated allowances. Assuming those inequalities would beg the question. The external prime autocorrelation statement does not directly provide uniform two-sided control for these varying signed tests.

[PrimeBridge](PrimeBridge.md) starts instead with $C(t)=\sum_{ab=t}g(a)g(b)$. Prime arguments alone see zero. The composite arguments recover $W=\sum_t C(t)K(t)$. Assign $t$ to $r=t/P(t)$, where $P(t)$ is its largest prime factor. For every representation the sign is $\mu(a)\mu(b)=-\lambda(r)$ with $\lambda$ the Liouville function. Each owner row $R(r)$ has a single sign. Summing absolute row masses costs at least $|V|^2$.

The proposed model $B(r)$ replaces the prime indicator in the cofactor loop by the density of primes at least five in its full dyadic interval, retaining the tie multiplicity and strip. Include model-only rows with true value zero. The loop identification is a hand argument. Lean's `padded` and `sufficient` give the assembly for any model under the stated cover and bounds.

| Independent input | Status |
|---|---|
| Signed model total $\left\lvert\sum_r B(r)\right\rvert\le C_1 n$ | Open |
| Accumulated error $\sum_r\lvert R(r)-B(r)\rvert\le C_2 n$ | Open, stronger than controlling the signed error |
| Both inputs imply $\lvert W\rvert\le (C_1+C_2)n$ | Conditional transfer |

One can instead regroup the replacement error **before** taking absolute values. If its exact expansion is $\sum_b\mu(b)H(b)$, separate the responses by sign of $\mu(b)$, pad the shorter list with zeros and pair the two lists bijectively. The sum of absolute paired differences bounds the signed error. Proving that cost uniformly linear would suffice together with the signed model estimate. Each response enters once, but this pairs aggregate rows only. It supplies no matching of the original physical contacts.

## Mirror branch and square-root scale

[Shared signs and mirror knots](RowMirror.md) gives the precise finite comparison, the independent error budget still required, and the (51, ±4) example. A projected diagonal can hide separate lifts. For arithmetic responses the relevant measurement is the sum of distances from the diagonal after keeping every endpoint sign shared. No knot count currently bounds that sum.

The scale is X=n². A linear bound in n means square-root cancellation on this square scale. The Atlas node Independent cancellation concerns the different sum V(X) of Möbius weights on (X/2,X] coprime to six. Its [VCancellation definition](../farey-character-bridge/CrystalBridge.lean) asks for every positive ε an eventual bound by a constant times X^(1/2+ε). The Atlas has a checked implication from that hypothesis to RH. A connection from this W route must account for the full band, other contributions and arbitrary cutoffs. The comparison link does not supply that transfer.

## Where the path stops

The prefix test and the two prime-model bounds are alternative sufficient routes. Neither is known to be necessary. A proof must derive its saving from the arithmetic at every scale, including the mean, any residual terms and any costs of returning to the original sites. No uniform saving or implication closing RH is established here.
