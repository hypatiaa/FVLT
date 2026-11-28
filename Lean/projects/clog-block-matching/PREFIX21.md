# Four Dirichlet characters and the Möbius prefixes modulo 12

The principal character satisfies the exponent-21 logarithmic bound unconditionally in Lean. The full proposition `Prefix21` is equivalent in Lean to the conjunction of the three remaining character bounds. Those three analytic estimates are still required for this route. [Principal theorem](PrincipalPrefix.lean#L112) · [Equivalence](Modes12.lean#L87)

## Exact transformation

Write Pᵣ(y) for the Möbius sum over 1 ≤ n ≤ y with n ≡ r modulo 12. Let Tⱼ(y) be the sum of μ(n)χⱼ(n) over the same prefix without a residue restriction. The following rows list the four characters in the order used by the Lean file. Each character vanishes at nonunits.

| Character | 1 | 5 | 7 | 11 | Bound in this replay |
|---|---:|---:|---:|---:|---|
| Principal | +1 | +1 | +1 | +1 | Proved |
| Lift of the real character modulo 3 | +1 | −1 | +1 | −1 | Required |
| Lift of the real character modulo 4 | +1 | +1 | −1 | −1 | Required |
| Product of the two real characters | +1 | −1 | −1 | +1 | Required |

Lean proves the rows are multiplicative characters, enumerates all four complex Dirichlet characters modulo 12, and verifies both transforms. Multiplying the prefix vector by this table gives the twists. Multiplying by the transpose and dividing by four recovers the residue prefixes. All identities hold at every real cutoff with the original floor convention. The proof uses Mathlib’s character orthogonality for the inverse transform. [Inversion](PrefixCharacters.lean#L27) · [Enumeration and forward transform](Modes12.lean#L28)

## Where the principal saving comes from

The old unconditional estimate bounds the ordinary Mertens function by C y exp(−α√log y). The existing two-prime sieve expands the principal twist as a finite sum of ordinary Mertens values at y/(2ᵃ3ᵇ). In the new proof each term is O(y/log²³ y) uniformly. For arguments at most √y this follows from the trivial bound. Above √y the exponential estimate gives all 23 logarithms. There are O(log² y) terms, yielding O(y/log²¹ y). This deduction imports the original quantitative Mertens and finite-sieve proof terms. [Principal proof](PrincipalPrefix.lean) · [Prior Mertens source](../arithmetic-fourier-rh/fragments/UnconditionalMertens.lean)

## First missing analytic estimate

For some fixed B > 0 and all sufficiently large real y, the first nonprincipal row requires

    |P₁(y) − P₅(y) + P₇(y) − P₁₁(y)| ≤ B y/(log y)²¹.

Equivalently this is cancellation of μ(n) times the real character modulo 3, restricted to odd n. The total over the four residues satisfies the required bound by the principal theorem. It gives no estimate on the difference between the two positive-sign residues and the two negative-sign residues. The other two signed differences are also necessary, by the proved forward transform. Part I, equation (1.13), gives the requisite residue bounds on paper. This replay includes no unconditional Lean proof of any of those three nonprincipal estimates. [Exact remainder](Modes12.lean#L87) · [Part I, equation (1.13)](https://arxiv.org/pdf/2204.03754#page=5)

## Replay

Set PREFIX21_LEAN_LIBRARIES to the colon-separated Lean build directories for PartILong12, CrystalBridge, CrystalBridgeConverseC1 and UnconditionalMertens. Run python3 replay_prefix21.py on Nucleus with the [driver](replay_prefix21.py). The driver checks the Mathlib revision, compiles the three new modules in a fresh directory against the existing proof libraries, kernel-checks each module, inspects the 11 exported theorem axiom reports, and logs source hashes. [Nucleus replay](PREFIX21_REPLAY.log)
