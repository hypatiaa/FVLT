# Fifteen checked results in arithmetic Fourier analysis

17 December 2026 · FVLT research supplement

The results cover finite estimates, local identities, and conditional transfers. The uniform signed cancellation bound and the simultaneous Liu Parts II–V construction remain open. The phase example concerns the squared observation. The Brocard result assumes a capacity inequality and makes no assertion about the full Diophantine equation.

| Lean source | Saved replay evidence | What the selected theorem says |
|---|---|---|
| [Clipping error on the Möbius band](WalshFaceTransfer.lean) | [WalshFaceTransfer.txt](evidence/WalshFaceTransfer.txt) | For a squarefree product RC coprime to six, the absolute signed band sum at cutoff X is at most the clipped face budget plus the clipping bound for RC. A uniform estimate still needs bounds for both terms. |
| [Hall charge along a finite path](Potential.lean) | [Potential.txt](evidence/Potential.txt) | If each step charges at most its allowance plus the drop in an integer potential, the total charge over L steps is at most the sum of the allowances plus the initial potential minus the final potential. |
| [Small-quotient Farey energy](SmallQuotient.lean) | [SmallQuotient.txt](evidence/SmallQuotient.txt) | Suppose every indicated coprime interval sum for every odd character modulo r has magnitude at most C for indices 1 through J. The sum of squared magnitudes of the weighted small-quotient twists is at most (JC)². |
| [Odd character energy at a prime](HardPrime.lean) | [HardPrime.txt](evidence/HardPrime.txt) | For prime p and 2H < p, sum the squared magnitudes of the short twists over all odd characters. The result is φ(p)/2 times the sum of the squared real input coefficients from 1 to H. |
| [Mellin transform of a log-Gaussian](LogGaussianMellin.lean) | [LogGaussianMellin.txt](evidence/LogGaussianMellin.txt) | For every complex s, the Mellin transform of the log-Gaussian kernel equals √π times exp(s²/4). This evaluates the smoothing kernel alone. |
| [Lifting an odd target at 2](DyadicLift.lean) | [DyadicLift.kernel.json](evidence/DyadicLift.kernel.json) | Suppose the form admits the stated digit expansion and is regular at unit values. For every odd target and every j ≥ 0 its normalized density modulo 2^(j+1) equals its density modulo 2. |
| [Regularity of the split form](DyadicForms.lean) | [DyadicForms.kernel.json](evidence/DyadicForms.kernel.json) | If the split form takes an odd value, at least one coefficient in its digit expansion is odd. This supplies the regularity needed for the lifting step. |
| [Rank-three unramified density](DyadicUnitFibre.lean) | [DyadicUnitFibre.kernel.json](evidence/DyadicUnitFibre.kernel.json) | For the unramified form of rank three, every odd target has normalized density 9/8 modulo 2^(j+1) for every j ≥ 0. |
| [Liu · recurrence bound with exponent 2403](LiuPartIIEquations26to29.lean) | [LiuPartIIEquations26to29.txt](evidence/LiuPartIIEquations26to29.txt) | Assume nonnegative error, multipliers at least one, the initial bound, the step inequality, and the stated tail bound. Then D at step n is at most the product of the first n multipliers times the sum of M₀ and b^(2403 n⁹ f) times D_dec. |
| [Liu · positivity of the local norm test](LiuPartIVCores.lean) | [LiuPartIIEquations26to29.txt](evidence/LiuPartIIEquations26to29.txt) | Given a positive local factor and a positive norm constant, their product is nonzero and positive. Establishing the two positive inputs is a separate obligation. |
| [Liu · matching products of local factors](LiuProp36PeriodExchange.lean) | [LiuPartIIEquations26to29.txt](evidence/LiuPartIIEquations26to29.txt) | At a fixed point, suppose the infinite factors match after scaling by κ and every listed finite factor matches for every modulus and character. The same κ then matches each complete product. |
| [Liu · injectivity from a peak and tail estimate](LiuProp39AndSec41Injectivity.lean) | [LiuPartIIEquations26to29.txt](evidence/LiuPartIIEquations26to29.txt) | Suppose every nonzero kernel vector would give T > 10 and A > 0 with A ≤ 2(4T+1)A/T¹⁹. That inequality is impossible, so the complex linear period map is injective. |
| [Squared walker returns every 30 steps](Momentum.lean) | [Momentum.txt](evidence/Momentum.txt) | Starting at 911, the squared state returns to its starting value exactly when the command count is divisible by 30, for any sequence of the two allowed commands. |
| [Phase returns of the two-mode state](Phase.lean) | [Momentum.txt](evidence/Momentum.txt) | After any prefix from 911, a continuation restores the squared state exactly when advancing by its length restores the relative phase of the 30-step, tooth-one ket. This holds for every carrier and initial phase parameter. |
| [Brocard · mixed Fourier mask budget](Budget.lean) | [Budget.txt](evidence/Budget.txt) | Assume positive a and b, fourteen groups of total weight 1405, the stated group bounds, and capacity at least 240240. The combined count is at least 26, so at most 214 of 240 slots remain. |

## Reproduction

Run `python verify.py` in this folder to check the release manifest offline. Each source matches its recorded SHA-256. The three dyadic JSON receipts were verified against the original source and receipt manifest. Host scratch paths were removed from text transcripts. The records cover the named targets. Budget has a compiler and axiom transcript. The other records include target kernel or leanchecker checks. The original LogGaussianMellin transcript omits its compiler version.

Run `python verify.py fetch` to download only the pinned public prerequisite sources to a new directory called deps. Review [the dependency list](dependencies.txt) before compiling. From an environment with the indicated dependencies built and on LEAN_PATH, run `bash replay.sh math`, `bash replay.sh phase`, or `bash replay.sh budget` separately. Use a fresh directory for each environment. The script compiles imports before their consumers and checks the selected release modules.

- Math uses Lean 4.35.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). This is a suggested environment for the unversioned Mellin transcript.
- Phase uses Lean 4.36.0, [PhysLib](https://github.com/leanprover-community/physlib/tree/9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0), and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Budget uses Lean 4.34.1 and Std. The external rank ceilings enter through the specified capacity model.

The paths in the [full atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#est?node=ctWalshFaceTransfer&theorem=ct-WalshFaceTransfer) and [minimal atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/liu-minimal/#node?id=ctWalshFaceTransfer&theorem=ct-WalshFaceTransfer) group the results by topic. A comparison edge does not assert a Lean import.
