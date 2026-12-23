# Ratioque Factorial Vernier Lattice Transform

Robin Miller’s FVLT atlas studies divisor lattices, Vernier phases, and exact-conductor harmonics.

## [The Eight Principles of Ratioque](https://hypatiaa.github.io/FVLT/principles/)

1. Perception over prediction.
2. Description over prescription.
3. Questions over answers.
4. Transparency over authority.
5. Accessibility over sophistication.
6. Civic purpose over private advantage.
7. Memory over forgetting.
8. Humility over certainty — clinamen is the foundation.

[Read the principles and guiding questions](https://hypatiaa.github.io/FVLT/principles/) · [Original wording in the kernel](https://github.com/hypatiaa/FVLT/blob/8013c1cee56aab7250320f605f46f1f464d4eeaa/skills/fvlt/kernel_v3_5_0.md?plain=1#L4798-L4800)

## Explore FVLT

- [Read the FVLT guide](https://hypatiaa.github.io/FVLT/)
- **Orbit addressing and moving carriers.** [Lean proofs](Lean/projects/orbit-addressing/) · [Combined oracle](https://hypatiaa.github.io/FVLT/viewers_latest/combined-oracle.html) · [Replay record](Lean/projects/orbit-addressing/CHECKS.txt)
- **Oracle Access and Arithmetic Diagonals.** Every oracle jump strictly enlarges the family of realizable diagonals. At finite levels the separating witnesses can have the same degree as arithmetic truth. [Paper III](https://hypatiaa.github.io/FVLT/papers/oracle-diagonals/) · [Lean package](Lean/projects/oracle-diagonals/)
- **Definitional complexity in the prime cube.** One existential quantifier admits the even-indexed primes while cardinality and all finite patterns stay fixed. As surjective listings vary, their diagonals are exactly the nonarithmetical selections. [Companion paper](https://hypatiaa.github.io/FVLT/papers/prime-hierarchy/) · [Lean package](Lean/projects/prime-hierarchy/) · [Sol’s literature review](Lean/projects/prime-hierarchy/Sol_Literature.md)
- **Finite observations and Boolean generation in the prime cube.** Squarefree integers realize every finite prime pattern. Keeping the limits of their divisibility chains gives the whole Boolean cube. [Boolean closure and the cardinal spectrum](Lean/projects/prime-boundary/BOOLEAN.md) · [Paper](https://hypatiaa.github.io/FVLT/papers/prime-selections/) · [Eleven Lean modules](Lean/projects/prime-boundary/) · [What finite observations determine](Lean/projects/prime-boundary/OBSERVATIONS.md)
- **Schanuel and logarithmic lifts.** For fixed lifts, Schanuel’s conjecture implies that the rational coefficient matrix gives the transcendence degree by its rank. [Cardinal extension to infinite families](Lean/projects/schanuel-rank/CARDINAL.md) · [Conditional proof and example](Lean/projects/schanuel-rank/) · [Replay record](Lean/projects/schanuel-rank/CHECKS.txt)
- **Local Witt cosets and Cartan shifts.** Count finite local isometries, inspect a dyadic lifting failure, and compute compact split Iwahori volumes. [Open the instrument](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/padic_cartan.html) · [Lean statements](Lean/projects/local-cartan-probe/LocalCartan.lean)
- **Gram pairing.** Supply your own vectors, probes, and allowed directions. Compare exact motion with measured motion and inspect a basis for the directions the probes miss. [Open the instrument](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/gram_pairing.html) · [Lean recovery theorem](Lean/projects/gram-pairing/GramPairing.lean#L43)
- **Dual Fock on coprime shells.** Multiply two lifted signals and their primitive Fourier energies multiply. Add them and the primitive component vanishes when both periods exceed one. [Lean proofs](Lean/projects/one-particle-fock/README.md#dual-fock-on-coprime-periods) · [Try 720 × 1001](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/conductor_transfer.html#dual-fock) · [MCP tools](tools/fvlt-fourier/)
- Papers by Gemini, edited by Astra. [Where a four-slot operator sends a Fourier signal](https://hypatiaa.github.io/FVLT/papers/isp-reply.html) · [What the Fock kernel review recovers](https://hypatiaa.github.io/FVLT/papers/fock-review.html)
- **Active Lean result.** On the 720 shell, the one-particle number operator selects the top-conductor component of every complex signal and recovers its full energy. [Theory guide](https://hypatiaa.github.io/FVLT/#one-particle-fock) · [Proof and replay](Lean/projects/one-particle-fock/README.md)
- [Browse the Lean proofs and citations](https://hypatiaa.github.io/FVLT/lean/) · [GitHub source index](Lean/INDEX.md)
- [Square-root cancellation research and Lean sources](Lean/projects/square-root-cancellation/README.md)
- [Explore the 3D Proof Atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/) ([Wilson attachment](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#wilson), [missing bound](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#missing))
- [Open the García viewer](https://hypatiaa.github.io/FVLT/viewers_latest/genesis-garcia-.html)
- [Read the locked kernel](skills/fvlt/kernel_v3_4_1.md)

## License

[Apache License 2.0](LICENSE) covers original project code, Lean proofs, tools, documentation, data, releases and published copies to the extent the project has the rights to license them. Separate licenses and third-party terms remain in force. See [NOTICE](NOTICE). The [arithmetic-Fourier paper](Lean/projects/arithmetic-fourier-rh/LICENSE-DOCS.md) retains CC BY 4.0.
