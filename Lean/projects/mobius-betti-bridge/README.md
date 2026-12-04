# The Möbius–Betti bridge and the signed FVLT obstruction

4 December 2026. Investigation by Codex, with a kernel coverage audit by a Sol worker.

## What the kernel actually compares

The locked kernel's §8.6, Part V.12, uses the **open divisor interval** between two distinct positive endpoints $x\mid y$. Dividing every label by $x$ identifies it with the proper part of the divisor lattice of $y/x$. Its reduced Euler characteristic is $\mu(y/x)$. A strict chain from bottom to top with $k$ edges contributes $(-1)^k$: dropping the endpoints leaves a simplex of dimension $k-2$, including the empty simplex for a direct edge. The degenerate interval $x=y$ instead uses the incidence convention $\mu(1)=1$. The cycle rank of a whole Hasse graph is a different calculation. [Locked kernel §8.6](https://github.com/hypatiaa/FVLT/blob/b80b78416f853eea79083bef0af3a83c7fce8722/skills/fvlt/kernel_v3_5_0.md#L4102) · [Wachs, Proposition 1.2.6](https://services.math.duke.edu/~ezra/PCMI2004/wachs.jcp.pdf#page=10)

For squarefree $r$ with $k$ prime factors the divisors are the subsets of those primes. The strict intermediate subsets form the barycentric subdivision of the boundary of a $(k-1)$-simplex. Thus the sign records the parity of the sphere dimension $k-2$. For a prime the open interval is empty. For example $(1,6)$ consists of two isolated points, so its reduced Euler characteristic is $+1$. For $(1,30)$ the proper subset chains form a hexagon, so the value is $-1$. Unsigned Betti totals would assign both examples one unit.

## Which interval carries the pair sign

Let $g=\gcd(a,b)$, $u=a/g$, $v=b/g$. On squarefree support, $g,u,v$ are pairwise coprime, and

$$\mu(a)\mu(b)=\mu(g)^2\mu(u)\mu(v)=\mu(uv),\qquad uv=\mathrm{lcm}(a,b)/g.$$

For $a\ne b$ this is the reduced Euler characteristic of $(g,\mathrm{lcm}(a,b))$. On the squarefree diagonal the coefficient is $+1$. If either original label is nonsquarefree the original coefficient must be zero, even when discarding $g$ would leave a squarefree quotient. For example $a=b=4$ would otherwise acquire a spurious $+1$. For $a=6,b=10$ the open interval $(2,30)$ consists of 6 and 10, giving $+1$, even though $\mu(60)=0$.

The [new Lean module](DivisorChainSign.lean) defines the signed chain count by appending the top edge and proves it equals Mathlib's arithmetic Möbius function on positive integers. It also proves the reduced-pair identity for arbitrary natural inputs with the squarefree guard. The strict checker audited eight target constants, with zero unsafe or partial constants and no failures, using pinned dependencies. The topological interpretation uses Philip Hall's theorem; this module formalizes the arithmetic and chain recursion, without a new Lean construction of simplicial homology. [Nucleus receipt](DivisorChainSign-replay.json)

## What happens to the actual four weighted rows

For the four strip correlations, a pair at row $j$ contributes once for each eligible cutoff $t\ge jab$, with coefficient $\mu(a)\mu(b)/j$. The experiment retained the original strip, shared multiplier, cutoff multiplicity, and $1/j$ weights. It compared a prime Möbius sieve on $a,b$ with a separate recursion over strict divisor-chain predecessors for the reduced ratio. On the entire small window $6,494,029\le t\le6,496,576$, the counts before the $1/j$ weighting were as follows.

| $j$ | Positive hits | Negative hits | Difference |
|---:|---:|---:|---:|
| 1 | 54,155,369 | 54,398,347 | −242,978 |
| 2 | 18,254,559 | 18,217,942 | +36,617 |
| 3 | 6,386,499 | 6,182,078 | +204,421 |
| 4 | 271,173 | 226,655 | +44,518 |

After weighting, the difference is exactly $-436199/3$, matching the earlier Sage result. This is the sum of the four correlation rows over the window. The full $J$ additionally contains the signed complement, the diagonal, and the strip-square term. [Exact Python replay](window_check.py) · [Four-row identity, both Sage windows, and the outstanding estimate](../four-correlation-shell/README.md)

**Where the obstruction survives.** For fixed coprime $(u,v)$ every admissible squarefree common multiplier produces the same sign. Changing $g$ changes how many cutoffs the pair can enter through $j g^2uv\le t$. Consequently, grouping by that multiplier and taking absolute values cannot detect cancellation across different reduced intervals. On the original 2-axis, doubling an odd squarefree label adds one independent prime and reverses its sign. The upper odd band has no partner below the cutoff, and its signed sum is exactly $M(X)$. Substituting interval Euler characteristics into that band reproduces the same equality. A testable next step is to pair **different** reduced intervals by adding a prime, while accounting for the actual difference in cutoff multiplicity and charging every negative capacity at most once. For the full problem the signed complement and diagonal must be accounted for together. A uniform upper bound on the remaining positive excess, or the corresponding lower bound on the shell mean of $J$, is still missing. [Upper-band Lean identity](../arithmetic-fourier-rh/fragments/ArithmeticFourierShellMertens.lean) · [Shell-mean criterion](../four-correlation-shell/JointBounds.lean)

## Where the Fourier construction already reaches RH

The [conductor bridge](../conductor-energy-bridge/ConductorBridge.lean) identifies the complete exact-conductor spectrum of the explicit **two-coordinate Mertens comb** and identifies its total energy growth criterion with RH. Its input signal already contains the signed coefficients $M(\lfloor X/a\rfloor)$. The theorem therefore does not show that an arbitrary two-frequency helix has this spectrum, or that making the spectrum visible bounds its growth.

We joined that result directly to the [Franel identity](../farey-character-bridge/FranelEnergy.lean). For $X\ge1$, any positive host $L$ divisible by every $1\le a\le X$, and $B=1$, the sum of all conductor energies equals **twelve times** the normalized Farey rank-discrepancy energy, which includes the $1/12$ offset. Nucleus compiled the Franel dependencies and kernel-replayed the joined declaration. The outstanding analytical estimate is $O_\delta(X^{1+\delta})$ for every $\delta>0$. [New Lean bridge](CombFranel.lean) · [Strict replay receipt](CombFranel-replay.json)

## Sol’s kernel audit and priorities

| Item | What the inspected sources support | Next deliverable |
|---|---|---|
| §9.7x, divisor helix | A replayed local source implements the shifted, prime-seated map on raw vectors. The link record covers components. | Identify the raw inputs with the ordered factorization of an actual divisor. Prove height and the displacement of one Hasse cover. Closure alone cannot label the Möbius sign: 30 and 900 both have zero apex defect but Möbius values −1 and 0. The inspected local definition is named `P97`. |
| II.3c, superclass and conductor | One-dimensional projectors, Ramanujan point-mass results, and a local line-energy definition exist. | Prove the exact image of the superclass projection at $q$ is the line spanned by $c_q$; derive the phase-loss dimension. [Kernel statement](https://github.com/hypatiaa/FVLT/blob/b80b78416f853eea79083bef0af3a83c7fce8722/skills/fvlt/kernel_v3_5_0.md#L544) |
| Composite Farey denominator | The prime-denominator character theorem explicitly requires primality. | Group gcd sectors that lift to the same character **before** squaring. Sol’s $N=40,q=8$ rational fixture gives $9/16$ for the squared magnitude of the lifted $\chi_4$ coefficient versus $17/16$ if squared separately. This would expose a specific interference term for the later estimate. [Prime case](../farey-prime-character-energy/FareyPrimeCharacterFormula.lean) |
| Liu’s actual first arrow | The available closure theorem accepts a Gram identity as an explicit hypothesis. | Exhibit its actual pairing data and prove the identity for those objects. A divisor-chain sign by itself supplies neither a Petersson evaluation nor an automorphic norm estimate. Sol inspected the local module `LiuFirstArrowGramClosure.lean`, line 985. |

## Verification and scope

Nucleus replayed the two target modules against pinned dependencies. The receipts enumerate the target constants and their axioms. The dependency builds were reused. The four-row experiment can be reproduced with `python window_check.py`. The growth estimate remains open. [Online kernel entry](https://hypatiaa.github.io/FVLT/kernel-atlas/#SEC-8.6-MOBIUS-BETTI-BRIDGE)
