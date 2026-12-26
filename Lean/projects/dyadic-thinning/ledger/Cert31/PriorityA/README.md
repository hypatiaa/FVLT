# Cubic witness · The analytic bridge

**Lean proved [cubicIngham](CubicIngham253.lean#L20) under the four hypotheses of the [locked challenge](https://github.com/hypatiaa/FVLT/blob/c905ef9/tools/fvlt-fourier/portable/targets/cubicIngham.prefix).** The band is bounded, all 158 frequencies satisfy |γ| < 120, the remainder is continuous on the closed rectangle, and the specified Laplace decomposition holds on the positive-real-part portion. The conclusion controls both scaled coordinate errors at every sufficiently large shift. The convergence itself is derived.

[Consumer253](Consumer253.lean) applies [the integral transfer](../Neon/Mod9Energy.lean#L872). Given these four hypotheses and a point where twice the squared modulus of the wave exceeds a nonnegative M, the sum of the two squared band coordinates exceeds M arbitrarily late. The witness inequality, boundedness and the pole data for the specific arithmetic example still require justification. Neither a numerical lower bound for that example nor RH or independent cancellation is claimed by this Lean package.

## How the proof works

- [KernelFixed253](KernelFixed253.lean) assigns 30/π at ±π/120. At each shift the integrand changes on at most two points. [NeonL1](NeonL1.lean) proves a continuous square formula, nonnegativity, integrability and both Fourier identities, including the corrected points.
- [Boundary253](Boundary253.lean) passes the continuous remainder to the imaginary axis. [Split253](Split253.lean) splits the damped spectral integral and [Bridge253](Bridge253.lean) identifies its limit. [Swap253](Swap253.lean) exchanges the integrals and [Abel253](Abel253.lean) removes the damping by dominated convergence. [Reduction253](Reduction253.lean) verifies measurability and joins the two limits. [NeonL2](NeonL2.lean) independently proves the convolution split using the same kernel.
- [Trace253](Trace253.lean) uses frequency −Y/(2π) to obtain the required sign in Fourier decay. [Pole253](Pole253.lean) reduces the causal oscillation to a truncated integral. [Assembly253](Assembly253.lean) combines all 158 limits. [CubicIngham253](CubicIngham253.lean) supplies the kernel identities and recovers the two scaled coordinates.
- [CubicSupport](CubicSupport.lean), [Scaling253](Scaling253.lean) and [Equivalence253](Equivalence253.lean) relate complex convergence and coordinate estimates. [Combined253](Combined253.lean) imports both branches together and proves the estimates for the original integral coordinates.
- [MicaTail](MicaTail.lean) proves normalization, an explicit inverse-cube tail bound and the corresponding limit for the original and repaired kernels. It also checks the analytic transfer with the same reduction.

## Replay and Comparator scope

Place [Mod9Energy.lean](../Neon/Mod9Energy.lean) here in a fresh copy. Use Lean 4.35.0 with matching Mathlib and include the working directory on LEAN_PATH. For each module M use `lean -o M.olean M.lean` and then `leanchecker M`. One valid order is

```
Mod9Energy CubicSupport Scaling253 Equivalence253 KernelFixed253
Trace253 Pole253 Assembly253 Boundary253 Split253 Bridge253
Swap253 Abel253 Reduction253 NeonL1 NeonL2 CubicIngham253
Combined253 MicaTail Consumer253
```

The adjacent logs include exact source hashes and requested axiom prints. The constant 1/(2π) is called `invTwoPi253` to coexist with the earlier theorem `scale253`. The tail proof imports NeonL1 by its published name.

The standalone Comparator compiler also accepted a single source with helper modules inlined under the unchanged target declaration (SHA-256 `2b59dc4934039c7f1e349ca77c7917009dfc32a437ab61d14ddcde0c2f724b0e`). This was a source compilation check, separate from the restricted tactic interface. The modular kernel replays recorded here verify the published sources independently.
