# Möbius balances on divisor shells

For a positive shell $N$, group its divisors by their residue modulo $m>0$. The signed balance on tooth $r$ is

$$
B_N(r)=\sum_{\substack{d\mid N \\ d\bmod m=r}}\mu(d).
$$

Raising the exponent of a prime already in $N$ leaves every balance unchanged. Every additional divisor contains a squared prime and has weight zero. Consequently, the squarefree divisors, which are exactly the divisors of the radical of $N$, carry the whole signed measure. The proof works with any integer weight on a divisor. In particular a cutoff $d\le X$ can be included on both sides. See `signedSum_radical`, `cutoff_balance_radical`, and `support_eq_radical_divisors`. [Lean source](MobiusResidueShells.lean)

For coprime positive shells $A,B$, each divisor $d$ of $AB$ has address $(\gcd(d,A),\gcd(d,B))$. Multiplication recovers $d$, and the two Möbius signs multiply. The theorem `balance_coprime` sums those products on each tooth. When a fresh prime $p$ enters, each old divisor $d$ acquires a partner $pd$ of opposite weight. The formula in `balance_new_prime` also works when $p$ divides the modulus. [FVLT toolkit](../../../tools/fvlt-fourier/README.md#index-calculus-signed-fibres-and-the-dual-shell)

| Shell | Divisors | Nonzero Möbius weights | Sum of absolute balances modulo 29 |
|---:|---:|---:|---:|
| 55,440 | 120 | 32 | 24 |
| 720,720 | 240 | 64 | 36 |
| 1,441,440 | 288 | 64 | 36 |

Lean checks every entry. Multiplication by 13 introduces a new prime in the first transition. Doubling in the second transition preserves the signed balances at **every** modulus. The theorem `clock_period_16` also identifies 720720 as the least common multiple of 1 through 16. A uniform cancellation estimate for sums over all integers through $X$ remains open.

Run `lake update`, `lake exe cache get`, and `lake build` in this directory. The Lake configuration pins mathlib and the toolchain file pins Lean. [Axiom audit](ShellAudit.lean) · [Kernel replay](REPLAY.txt)
