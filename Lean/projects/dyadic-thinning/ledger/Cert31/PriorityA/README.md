# Cubic witness · Kernel repair and analytic bridge

We want to use the 158 frequencies at cutoff 120 in [the conditional transfer](../Neon/Mod9Energy.lean#L872). The [locked Comparator challenge](https://github.com/hypatiaa/FVLT/blob/c905ef9/tools/fvlt-fourier/portable/targets/cubicIngham.prefix) assumes a bounded band, interior frequencies and a Laplace expansion with continuous remainder on the specified rectangle. It asks for the scaled integral approximation. The arithmetic verification of those assumptions for the witness is a separate task.

## Which values change?

In [CubicSupport](CubicSupport.lean), the formula for `ker253` has zero denominator at ±π/120. Lean evaluates division by zero as zero. [KernelFixed253](KernelFixed253.lean) assigns 30/π at each of those inputs. At a fixed shift Y, the new integrand may differ from the old one only at Y ± π/120. That two-point set has measure zero, so `convFixed253` recovers the original convolution at every Y. The correction is additive and preserves the pinned Comparator definition. The point values in this module are definitions. No limit at either point is needed for the almost-everywhere argument.

## How much does the coordinate transfer prove?

[CubicSupport](CubicSupport.lean) converts convergence of a complex difference to estimates on both scaled coordinates. [Scaling253](Scaling253.lean) moves the scale √2 and the coordinate projections through the integral under the displayed integrability assumption. [Equivalence253](Equivalence253.lean) proves the converse as well. Under this assumption the coordinate and complex formulations are equivalent. Replacing one by the other leaves the analytic estimate to prove.

## Two parts of the analytic estimate

[Trace253](Trace253.lean) substitutes −Y/(2π) into the Fourier decay theorem to match exp(i t Y). It treats the trace of H on the imaginary axis with the window supported on [−120,120]. Lean’s integral is defined to be zero for nonintegrable functions. The decay statement does not by itself justify an exchange of integrals or convergence to the boundary trace.

[Pole253](Pole253.lean) shifts one causal oscillation into a truncated integral against the kernel. With kernel integrability and a Fourier transform value at frequency g as hypotheses, the omitted tail tends to zero. This avoids differentiating the window to isolate that pole.

## Assembly and remaining hypotheses

[Assembly253](Assembly253.lean) combines those limits for all 158 terms. Its theorem `coordinatesFinal253` gives the conclusion of the locked challenge under three explicit assumptions.

1. The corrected kernel is integrable.
2. Its transform takes the required window values at all 158 frequencies.
3. At every shift, the convolution is the sum of the boundary remainder divided by 2π and the 158 residue-weighted causal convolutions.

The third item is an identity to derive from the Laplace formula. The theorem does not assume the target limit. It also does not construct that identity, establish these assumptions from the locked premises, or certify actual pole and residue data.

## Replay

Use Lean 4.35.0 and a matching Mathlib build. Place [Mod9Energy.lean](../Neon/Mod9Energy.lean) and the modules here in one working directory with that directory on LEAN_PATH alongside Mathlib. Build Mod9Energy, CubicSupport, Scaling253 and Equivalence253 in that order. KernelFixed253 imports CubicSupport. Build Trace253 and Pole253 after KernelFixed253. Finish with Assembly253. For each module M run `lean -o M.olean M.lean` and then `leanchecker M`. Each adjacent log records the exact source SHA-256, build and replay status, and any requested axiom prints. The checks apply to the stated theorems with their hypotheses. They do not validate external numerical enclosures or prove independent cancellation.
