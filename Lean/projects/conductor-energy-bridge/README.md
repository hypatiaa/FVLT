# The Mertens comb has coherent energy on each exact conductor

For any positive host length $L$ divisible by every integer from 1 to $X$, the finite Fourier transform of Opus’s comb is constant on each exact-conductor shell. On an active shell $q\mid L$, its value is $L S_B(\lfloor X/q\rfloor)/q$. The shell is active precisely when $q\le X$ and $q$ is coprime to $B$. All other shells have coefficient zero. The Lean statement also covers $X=0$ and $B=0$. [Completed theorem](ConductorBridge.lean)

The multiplicity of the shell is $q^2j(q)$. Squaring the common Fourier coefficient, summing over those frequencies, and applying the kernel’s $L^{-2}$ normalization leaves exactly

$$
E_q^{\mathrm{full}}(Y)=j(q)\,S_B(\lfloor X/q\rfloor)^2.
$$

## How the proof runs

1. In one coordinate, the comb supported on multiples of $a\mid L$ has Fourier coefficient $L/a$ when $L/a\mid k$ and zero elsewhere. This follows by summing a finite geometric progression at a primitive root of unity. The two-coordinate transform factors into the product of these sums. The arithmetic equivalence $L/a\mid k\iff \operatorname{ord}_L(k)\mid a$ makes the condition on a frequency pair exactly $q\mid a$. [Fourier calculation](CombDFT.lean) · [Order and divisibility](OrdDvd.lean)
2. Summing the surviving teeth and substituting $a=qk$ gives the divisor-restricted Mertens sum in the existing theorem `S_from_M`. This identifies the coefficient, with its sign, before taking a squared norm. [Arithmetic reindexing](ConductorArithmetic.lean)
3. For each $d\mid L$, exactly $d$ frequencies in one coordinate have order dividing $d$, hence exactly $d^2$ pairs do. Möbius inversion over the divisors gives $J_2(q)=q^2j(q)$ pairs of exact order $q$. [Multiplicity proof](OrderCount.lean) · [Normalization and assembly](SpectrumAssembly.lean)

For example, with $B=1,X=6,L=60$, all eight frequencies of conductor 3 have the same unnormalized coefficient 10. Their full energy is $8\cdot10^2/60^2=2/9$. Conductor 10 has 72 frequencies and coefficient zero because it exceeds the cutoff.

## Consequence and remaining estimate

B2 sums the shell identity to the v2.6.4 coherent energy. B3 applies the pre-existing equivalence with RH to the **total conductor spectrum of this explicit comb** on the canonical host. The independent analytic target remains an upper bound of order $X^{1+\delta}$ for that total, for every positive $\delta$ and a fixed modulus. B1 gives the arithmetic meaning of every summand. [B2 and B3](ConductorBridge.lean)

## Replay

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 were used on Membrane. The transcript records the seven module hashes and the axioms of B1, B2, and B3. Host directory prefixes have been omitted. The arithmetic predecessor is the adjacent project's Verified.lean, SHA-256 297cc74563e151ea7bdf7732a6bd2da0898e6444b890e2a5754c30881084b536. [Replay transcript](REPLAY.log) · [Arithmetic predecessor](../arithmetic-fourier-rh/Verified.lean)