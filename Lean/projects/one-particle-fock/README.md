# FVLT conductor energy as a one-particle number operator

Robin Miller's FVLT construction · Lean formalization by Astra 6.2 in collaboration with Robin · 2 December 2026

Which part of a Fourier signal belongs to the top conductor? On the 720 shell, FVLT answers by keeping the Fourier bins whose indices are coprime to 720. The same operation has an exact description on the **one-particle sector of polynomial Fock space**. Encode each Fourier amplitude as the coefficient of a variable. The number operator for that variable keeps precisely that term of the linear polynomial. Adding the number operators for the coprime bins therefore picks out exactly the FVLT projection. Lean verifies this for every complex signal of period 720. [Operator identity](FockCheck.lean#L195)

## The verified identity

Let $\alpha_k=\widehat{x}(k)/720$ for the negative-sign forward discrete Fourier transform, and encode the signal as the linear polynomial $F_x=\sum_{k\bmod720}\alpha_k w_k$. Write $P$ for the top-conductor projection and $U$ for the set of bins coprime to 720. On polynomials, the mode-number operator is $n_k=w_k\partial/\partial w_k$. On degree one it selects the coefficient of $w_k$. Hence

```math
\left(\sum_{k\in U} n_k\right)F_x=F_{Px}.
```

Using the ordinary coefficient inner product on linear polynomials and FVLT's sum of squared magnitudes over one period, the energy identity is

```math
E_{720}^{\mathrm{full}}(x)
=\lVert Px\rVert_{\mathrm{sum}}^2
=720\,\mathrm{Re}\!\left\langle F_x,\left(\sum_{k\in U}n_k\right)F_x\right\rangle
=720\sum_{k\in U}|\alpha_k|^2 .
```

The factor 720 comes from the amplitude normalization. The inner product here is an unnormalized quadratic form, so scaling the signal scales its energy by the squared magnitude of that factor. The quantity measured is the energy of the whole conductor subspace. [Energy theorem](FockCheck.lean#L214) · [Kernel energy conventions](../../../skills/fvlt/kernel_v3_4_1.md#L121)

## When 96 paired modes suffice

The 192 coprime bins form 96 pairs $k,-k$. The historical proposal kept one representative from each pair. Input type determines how much information that preserves.

| Signal on the 720 shell | What the 96 representatives tell us |
|---|---|
| Real | The two bins in each pair have equal power. Full conductor energy is **1440** times the sum of squared representative amplitudes. |
| Complex | Opposite bins can carry independent amplitudes. A unit-amplitude tone at bin **719**, the partner of bin 1, has full conductor energy **720** and representative mass **0**. |

The tone gives an exact counterexample to the historical equality on complex input. It also explains the repair: use both signs for a general signal, or use conjugate symmetry and the stated scale for a real one. [Real-signal theorem](FockCheck.lean#L277) · [Complex counterexample](FockCheck.lean#L302)

## What happens to the Virasoro proposal

On the polynomial domain, multiplication by a variable creates an excitation, differentiation annihilates one, and their commutator is the identity for the same mode and zero for distinct modes. Each number operator returns the exponent of its variable on a monomial. These operators can be built directly on the 96 paired labels. [Polynomial construction](FockCheck.lean) · [Historical kernel §§12–13](../../../skills/fvlt/kernel_v3_4_1.md#L2297)

The proposed Virasoro derivation encounters a specific obstruction at mode 1. Its normalization contains $\sqrt{(c/12)(1^3-1)}=0$. The ordinary relation gives $[L_1,L_{-1}]=2L_0$. Imposing the proposed central-only formula on the same pair makes that bracket zero. The degree-zero relation then forces every generator $L_k$ to vanish. The Lean theorem states the algebra hypotheses explicitly. [Virasoro obstruction](FockCheck.lean#L66)

The result established here is the degree-one energy interpretation. Extending it to the historical exponential coherent-state encoding would require a completion, convergence, operator domains, and an energy theorem for those states.

## Dual Fock on coprime periods

Use the normalized Fourier coefficients $\alpha_i=\widehat a(i)/m$ and $\beta_j=\widehat b(j)/n$. For positive coprime periods $m,n$, a product of the two periodically lifted signals has coefficient $\alpha_i\beta_j$ at $k=ni+mj\pmod{mn}$. This map visits each combined bin exactly once. The output bin is primitive exactly when both input bins are primitive. Summing its squared coefficient magnitudes with the period normalization gives $E_{mn}(ab)=E_m(a)E_n(b)$. Here $E$ denotes the squared norm of the top-conductor projection. For an additive lift the Fourier coefficients lie on the two axes. When $m,n>1$, its entire top-conductor projection is zero. [Product theorem](DualCRT.lean#L115) · [Additive theorem](DualAdditive.lean)

For $720\times1001$, the two factors have 192 and 720 primitive bins. Together they give 138240 bins or 69120 opposite-frequency pairs. Lean also proves the degree-one number-operator energy identity at any positive period, including 1001. These results concern finite signals in the one-particle construction. The historical coherent-state extension would require a separate analytic proof. [Counts](DualCounts.lean) · [1001 specialization](DualFock.lean#L110) · [Interactive example](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/conductor_transfer.html#dual-fock)

Claude Opus proposed the product and additive tests after revisiting Robin’s historical CRT construction. The general Lean proofs and exact MCP implementation formalize what those numerical tests suggested. The [dual-shell audit](DualAudit.lean) and [kernel replay](DUAL_REPLAY.txt) record the new declarations. To replay them in the environment described below, compile `FockCheck`, `DualFock`, `DualCounts`, `DualCRT`, and `DualAdditive` in that order, each with `lean -DwarningAsError=true -o MODULE.olean MODULE.lean`. Then run `lean -DwarningAsError=true DualAudit.lean` and `leanchecker MODULE` for each compiled module.

## Reproduce the original 720 check

Nucleus compiled [FockCheck.lean](FockCheck.lean) with Lean 4.35.0 and Mathlib at commit [56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). The [audit](Audit.lean) prints the axioms for all 28 public theorems. Only `propext`, `Classical.choice`, and `Quot.sound` occur across their dependencies. The [receipt](REPLAY.txt) contains both Lean source digests and the successful kernel replay.

From a shell initialized by `lake env bash` in a Mathlib project at that revision, change to this packet directory and run:

```bash
export LEAN_PATH=".:$LEAN_PATH"
lean -DwarningAsError=true -o FockCheck.olean FockCheck.lean
lean -DwarningAsError=true Audit.lean
leanchecker FockCheck
```
