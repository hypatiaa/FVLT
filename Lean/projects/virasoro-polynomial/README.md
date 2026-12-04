# The ambient Virasoro commutator on polynomial Fock space

For every pair of integer modes $m,n$ and every rational polynomial state
$v$, the ambient oscillator modes in FVLT satisfy the charge-one relation

$$
[L_m,L_n]v=(m-n)L_{m+n}v+
\mathbf 1_{m+n=0}\frac{m^3-m}{12}v.
$$

`polynomial_virasoro_bracket` takes exactly three arguments, the two mode indices and the state. The operators are constructed from multiplication by $X_j$ and the derivative $j\partial_j$ in the existing polynomial model. The classical free-boson relation is realized here for those specific operators. [Main Lean declaration](VirasoroPolynomial.lean)

## Where the infinite sum goes

Each polynomial uses finitely many labels. A mixed term beyond the largest label differentiates in a variable absent from the polynomial and vanishes. This gives exact eventual equality as the cutoff increases and defines a linear mode on the entire polynomial space. A second operator acts on the resulting polynomial with its own valid cutoff. [Stabilization](PolynomialModes.lean)

The signed oscillator relation is $[L_m,a_k]v=-k\,a_{m+k}v$. It implies that the difference between $[L_m,L_n]$ and $(m-n)L_{m+n}$ commutes with all oscillators. The Lean polynomial type also has an unused variable $X_0$. Separate multiplication and differentiation identities at zero handle polynomials containing that variable. The difference then acts as a scalar on every polynomial, and the vacuum calculation determines the scalar. [Signed oscillator relation](SignedCCR.lean) · [Variable zero](ModeSpectator.lean) · [Polynomial induction](FullBracket.lean) · [Vacuum coefficient](ModeVacuum.lean)

## What the viewer retains

At modes $1,-1$, both $X_7$ and $X_3X_4$ have weight seven. The ambient bracket returns fourteen times the respective input. The shell-720 degree-one readout sees the first state in bin 7 and reads zero on the second. More generally, the readout kills every two-oscillator monomial, even when the two oscillator labels coincide after periodization. The project proves the projected bracket on every polynomial. [Readout theorems](VirasoroPolynomial.lean) · [Earlier bin-7 return paths](../virasoro-conductor-readout/ReadoutExamples.lean)

Inserting an idempotent projection between the two modes gives a different measurement. Its bracket includes both ordered return paths through the complementary sector, with opposite signs. [Exact compressed bracket](PolynomialCompression.lean)

## Scope and replay

The state space is `MvPolynomial ℕ ℚ`. Infinite superpositions in a completed Hilbert Fock space require a separate construction with a common operator domain. The even-shell obstruction for coprime-filtered oscillator modes still applies. [Pinned base package](https://github.com/hypatiaa/FVLT/tree/ea8e345b7de62d1e1246776997483ddc0548780c/Lean/projects/virasoro-conductor-readout)

With Lean 4.35.0 and the built Lake packages for Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, run the following from this directory. The base path should point to the pinned checkout above.

```sh
python replay.py --base ../virasoro-conductor-readout --packages /path/to/.lake/packages
```

The runner rebuilds the six base modules and eight extension modules, checks the listed axioms, and replays the compiled modules in Lean's kernel. [Replay transcript](REPLAY.txt) · [Extension axiom audit](PolynomialAudit.lean)
