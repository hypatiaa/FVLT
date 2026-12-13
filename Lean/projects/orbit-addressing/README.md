# One carrier for a family of orbits

Robin Miller and Astra (OpenAI ChatGPT) · FVLT research note

## 1. Which diagonal?

The reference particle starts at zero and has speed $d$. A target starts at $a$ and has speed $k$. At the same clock time $s$, the pair of positions is $(ds,a+ks)$ in $(\mathbb Z/N\mathbb Z)^2$. A meeting means this pair is on the diagonal. A particle constrained to move *along* the diagonal in this product cannot leave it. The moving reference here is one coordinate of the pair. Equality of phase is a stronger test than coincidence of cosine shadows.

Fix $N>0$. Times, speeds and offsets in the discrete model are residues modulo $N$. Negative speeds wrap around. All results below are in namespace FVLT.Address unless stated otherwise.

## 2. Individual addressing and a common clock

In FVLT/Rendezvous.lean, diagonal reduces a meeting to $(d-k)s=a$. With $g=\gcd((d-k)\bmod N,N)$, reachable proves a meeting exists exactly when $g$ divides the offset. The relative motion has $g$ cycles of length $N/g$ by relative_cycles and the imported FVLT.Container results.

For a set $K$ of target speeds, addresses means

$$
\forall k\in K\ \forall a\ \exists s\quad ds=a+ks.
$$

Theorems family_gcd and unique_address give the exact criterion $\gcd(d-k,N)=1$ for every $k$. The unique meeting time modulo $N$ is $(d-k)^{-1}a$ by solve. One reference can serve the entire family at different times. The time decodes the offset given the target speed. It cannot in general identify both speed and offset.

For a specified list of speeds and offsets $(k_i,a_i)$ under that criterion, common_clock proves that one shared meeting time exists exactly when all decoded times coincide. This is stronger than individual reachability. At $N=35,d=1$, the speeds 5 and 7 are both addressable. With offsets 1 and 1 they give times 26 and 29 respectively. The second time solves $-6s=1$ modulo 35. No meeting time works for both of these offsets.

## 3. Choosing the reference from the factorization

For every prime $p\mid N$ define $V_p=(\mathbb Z/p\mathbb Z)\setminus\{k\bmod p:k\in K\}$. ReferenceChoice.lean proves the following.

- reference_test says a specified $d$ works exactly when $d\bmod p\in V_p$ for every prime divisor.
- reference_exists says a reference exists exactly when every $V_p$ is nonempty. Pick one unoccupied residue for each prime and use prime_crt to combine them.
- no_all_speeds rules out the family of every speed when $N>1$. A target traveling at the reference speed keeps a constant offset.

In MovingReference.lean, moving_reference additionally requires $d\ne0$. With $R=\operatorname{rad}(N)=\prod_{p\mid N}p$, the exact extra condition is

$$
R<N\quad\text{or}\quad \exists p\mid N\ \text{prime with }V_p\setminus\{0\}\ne\varnothing.
$$

Lean writes the first alternative as $N\nmid R$, equivalent since $R$ is a positive divisor of $N$. If zero already works, a nonzero vacancy can replace its residue at one prime. If the only choices are zero at every prime, every admissible $d$ is a multiple of $R$. Thus $d=R$ moves precisely when $R<N$. For example, $K=\{1\}$ gives only a stationary reference modulo 2, while $d=2$ works modulo 4. When $N=1$ the unique reference is stationary.

A moving reference need not visit every position itself. If the reference must traverse the entire container, apply reference_exists to $K\cup\{0\}$. This forces $d$ itself to be a unit. This last application is a deduction from the theorem.

## 4. Combined Formula Instrument

[Live viewer](https://hypatiaa.github.io/FVLT/viewers_latest/combined-oracle.html) · [Inspected source, pen geometry](https://github.com/hypatiaa/FVLT/blob/2dc66a8a4eb919f205edabffaa8c88984275cf71/viewers_latest/combined-oracle.html#L477-L514) · [Projection definitions](https://github.com/hypatiaa/FVLT/blob/2dc66a8a4eb919f205edabffaa8c88984275cf71/viewers_latest/combined-oracle.html#L323-L332)

Set $N=2Q$, $p=Qt_1$, $u=s/(2Q)$ and $b=\beta/(2\pi)=j/240$. The quotient phases in turns are $pu-b$ for the center and $(p+c t_2)u$ for $c=\pm1$. Hence the difference depends only on $-c t_2 u-b$. Varying $t_1$ changes the shared carrier motion but cancels from the relative equation. If $t_1=0$, the center is stationary. At integer ticks $p$ modulo $2Q$ is zero or $Q$ according to parity. The free choice of $d$ in Section 3 models a separate reference, whereas the viewer couples the three speeds.

**Continuous clock.** OracleContinuous.lean represents turns by the complex exponential. For $t=|t_2|>0$, the displayed traversal divisor $D=\gcd(|p|,t)$ satisfies $0<D\le t$. Theorems forward_hit and reverse_hit prove that each outer pen separately meets the center for every $b$ within $0\le u<1/D$. Theorem both_continuous proves that a common time exists exactly when $2b$ is integral. The slider_opposites specialization gives $j=0$ or $120$. At $t_2=0$ the relative phases are constant and stationary_relative requires $b$ integral. The continuous result concerns the exact curve, independent of sample or frame rate.

**Integer ticks.** OracleGrid.lean treats $s$ as an integer, not the viewer’s continuous slider. On the $N$-tooth grid, pen_reachable requires $\gcd(t,N)$ to divide the beta address in teeth. Theorem both_pens additionally requires twice that address to vanish. For the actual slider, slider_hit clears the denominator on a $240N$ grid and gives

$$
240\gcd(t,N)\mid Nj.
$$

At $Q=8,t_2=3$ each outer pen reaches all 16 tooth addresses, i.e. exactly the slider indices divisible by 15. Both meet the carrier together at indices 0 or 120, at separate clock settings for the two indices. At $j=120$, $s=8$ works. At $j=0$, $s=0$ works.

The bridge from the viewer to the Lean variables is a source-level derivation. The theorems cover exact phase equalities. They do not certify the JavaScript renderer, projected pixel collisions or a camera-dependent intersection. The viewer is unchanged.

## 5. Reproduction

Use Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Run sha256sum -c SHA256SUMS from this folder. From the pinned Mathlib checkout with dependencies available run lake env bash /absolute/path/to/FVLT_Orbit_Addressing/verify.sh. The script builds all six modules afresh, checks every named theorem's axiom report and replays each with leanchecker against imported environments. See CHECKS.txt. This is project-level replay, without rebuilding or replaying the full Mathlib graph.

The five new modules contain 30 named theorems. The included Container.lean contributes 12 earlier ones. Run python3 check_examples.py to repeat the separate finite checks in examples.txt. These checks exhaust speed families for sizes 1 through 16 and the integer slider criterion for the viewer's ranges of Q, signed t₂ and j.
