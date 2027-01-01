# Small-prime rosette and the Riemann hypothesis

[From the rosette to zeta zeros and the white-ring comparison](RingProof.md) · [Nucleus replay](RosAudit.log)

One turn of the rosette gives a polynomial whose coefficient at each retained divisor index $d$ is $M(\lfloor X/d\rfloor)$. Keep all $1\le d\le X$ whose prime factors are at most $\sqrt X$. A point is loud when the squared magnitude of this polynomial exceeds the specified threshold.

## What remains open

For every $\varepsilon>0$, prove that some $c,K>0$ satisfy the following inequality for every sufficiently large integer $X$:

$$
\operatorname{length}\{s\in[0,1]: |C_X(s)|^2 > X^{1+\varepsilon}\} \le K X^{-c}.
$$

Lean proves that this assertion is equivalent to Mathlib's Riemann hypothesis. [Continuous criterion](ArcRH.lean) · [Finite-clock criterion](RosetteRH.lean)

## Counting and the arithmetic attachment

The auxiliary polynomial vanishes at the crossings of a chosen level. Root counting bounds the error between the loud tick fraction and loud arc length by $H/Q$, the occupied frequency span divided by the clock period. The fourth-moment estimate then connects tick rarity to the growth of the unweighted fair-clock energy. Its $d=1$ contribution is $M(X)^2$. This is the attachment to the arithmetic-Fourier project's Mertens criterion. [Level roots](ArcDiscrepancy.lean) · [Sampling error](ArcSharp.lean) · [Energy and tick rarity](CoreTail.lean) · [Mertens bridge](RosetteRH.lean) · [Compiled references](AtlasEdges.txt)

## Verification

On 29 November 2026 the 35 modules in [RosettePackage.lean](RosettePackage.lean)'s local import closure passed a combined fresh kernel replay on Nucleus using Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The imported [arithmetic-Fourier Verified.lean](../arithmetic-fourier-rh/Verified.lean) has SHA-256 `297cc74563e151ea7bdf7732a6bd2da0898e6444b890e2a5754c30881084b536`. With those dependencies built, run [replay.py](replay.py) with the paths described by its `--help` option. [Fresh replay receipt](FreshReplay.txt) · [Source hashes](SHA256SUMS.txt) · [Endpoint axioms](CheckRoutes.txt)
