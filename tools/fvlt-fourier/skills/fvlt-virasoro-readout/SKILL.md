---
name: fvlt-virasoro-readout
description: Interpret the FVLT Fourier MCP VirasoroReadout on finite polynomial states and answer domain, cutoff, and commutator questions for infinite Fock superpositions.
---

# FVLT Fourier Virasoro readout

For a finite rational polynomial, use `VirasoroReadout` in `polynomial` mode. For example, `{"mode":"polynomial","m":2,"n":-2,"state":[{"coefficient":1,"labels":[7]}]}` evaluates both orders on $X_7$ and gives $57X_7/2$ for their difference. Apply any conductor readout after taking the ambient bracket. Label computations on a finite prefix of an infinite sum with the chosen cutoff. For irrational amplitudes, compute the action on each polynomial basis vector first and then apply its scalar by linearity. [Polynomial theorem](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-polynomial/VirasoroPolynomial.lean#L15)

## Choosing the domain for an infinite state

Use the complexified ambient Fock space with its oscillator norm. The variable $X_0$ is a spectator. Write $v_E$ for the component at energy $E$. Membership in $D_k$ means $\sum_{E\ge0}(1+E)^{2k}\|v_E\|^2<\infty$. Ask which operation the state must support.

| Operation | Domain in the written FVLT construction |
| --- | --- |
| One specified closed mode $T_m$ | Check $\sum_E\|L_m(E)v_E\|^2<\infty$. The intersection over **all** single modes is $D_1$. |
| Every ordered product $T_mT_n$ | The common domain is $D_2$. Here both orders converge under the original oscillator cutoffs and their difference satisfies the charge-one bracket. |
| Arbitrarily many successive mode applications | $D_\infty=\bigcap_{k\ge0}D_k$ is the largest common invariant domain. |

The written proof identifies $T_m^*=T_{-m}$ with equality of adjoint domains. Square summability alone gives only $D_0$. For example, amplitudes $1/(1+E)$ on unit energy vectors, one for each $E\ge1$, give a finite Hilbert norm and a divergent $D_1$ sum. [Domain and cutoff proof](references/REPORT.md)

## Worked infinite state

Set $u_E=X_E/\sqrt E$ for $E\ge1$. These are orthonormal, and $T_0u_E=Eu_E$. For $\psi=\sqrt3\sum_{E\ge1}2^{-E}u_E$, the squared norm is $3\sum_{E\ge1}4^{-E}=1$. Every weighted moment is finite because exponential decay dominates each fixed power of $E$. Thus $\psi\in D_\infty$, and

$$[T_2,T_{-2}]\psi=4T_0\psi+\tfrac12\psi.$$

The output coefficient of $u_E$ is $(4E+1/2)\sqrt3\,2^{-E}$. Cutting the input after energy $K$ omits squared norm $4^{-K}$. This is the **input** tail. For the bracket output the omitted squared norm is $3\sum_{E>K}(4E+1/2)^2 4^{-E}$. [Worked example](references/REPORT.md#4-one-actual-infinite-state)

## What Lean covers

The Nucleus replay covers 49 declarations in three modules. The occupation proof checks weighted basis adjointness, the recurrence derives a linear energy bound from paired block hypotheses, and the abstract Hilbert proof checks density, invariance, closed graph, the second-moment criterion for products, and the charge-one bracket on smooth vectors under the block hypotheses. The concrete identification of all FVLT blocks, the full adjoint-domain identification, and the original oscillator-cutoff convergence are established in the written argument. Their end-to-end Lean integration remains open. [Occupation basis](references/VirasoroOccupation.lean) · [Energy bound](references/VirasoroEnergyRecurrence.lean) · [Hilbert transfer](references/VirasoroHilbertDomain.lean) · [Nucleus replay record](references/REPLAY.md)
