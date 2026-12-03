# Finite local Cartan and orbit tests

This project proves the matrix step in Liu’s split-place Cartan argument and the finite counting formulas for testing a flag stabilizer or a conjugacy orbit.

## Local arithmetic in the source

The progression is d ≡ 9239 mod 18480, where d is prime. Section 4 defines K = ℚ(√−d), E = K(ζ_q₁), and F₀ = E⁺. The modulus factors as 2⁴ · 3 · 5 · 7 · 11. The primes 2, 3, 5, 7, and 11 split in K. For 2 the relevant congruence is −d ≡ 1 mod 8. For the four odd primes it is −d ≡ 1 mod p. The theorem `progression_residues` verifies all five signed congruences for every integer in the progression. Liu supplies the field-splitting deduction. [Section 4, p. 24](https://arxiv.org/pdf/2611.38136v1#page=24) · [Explicit splitting, p. 246](https://arxiv.org/pdf/2611.38136v1#page=246)

K/ℚ ramifies at d. In E/F₀ each finite place is split or unramified. Section 4.2 proves this from inertia on K and the cyclotomic component. The paper also addresses the split dyadic case explicitly. Ramification at 2 in ℚ(i)/ℚ describes a different local extension. The two marks in Proposition 9.4 are split, with local compact group GLᵣ(Oᵥ). Proposition 4.1 chooses the two level primes in a congruence class equal to 1 modulo a multiple of 18480. [Proposition 4.1, p. 25](https://arxiv.org/pdf/2611.38136v1#page=25) · [Section 4.2, p. 26](https://arxiv.org/pdf/2611.38136v1#page=26) · [Proposition 9.4, p. 70](https://arxiv.org/pdf/2611.38136v1#page=70) · [Dyadic split calculation, p. 185](https://arxiv.org/pdf/2611.38136v1#page=185)

## Cartan conjugation

For a diagonal a with aᵢᵢ = π^eᵢ, `conjugate_entry` computes (a U a⁻¹)ᵢⱼ = π^(eᵢ−eⱼ) Uᵢⱼ over any field and any nonzero π. Both exponents and shifts are signed. `elementary_unipotent` computes the entire conjugate of I + x Eᵢⱼ. At a strict cut in a decreasing array of integer exponents, all upper cross-block indices satisfy eᵢ−eⱼ ≥ 1.

`cut_reduction` formalizes the complete upper-block conclusion. Choose ring homomorphisms O → k and O → κ with k a field, and let ϖ have nonzero image in k and zero image in κ. Suppose each nonzero entry of an O-matrix N has positive shift. The theorem constructs an O-matrix B lifting the displaced entries such that a(I+N)a⁻¹ = I+B after mapping to k, and I+B = I after reduction to κ. Explicitly, Bᵢⱼ = ϖ^max(eᵢ−eⱼ,0) Nᵢⱼ. No restriction on residue characteristic occurs in this proof. Liu’s subsequent coinvariant and supercuspidality arguments require local representation theory. [Proposition 9.4, p. 70](https://arxiv.org/pdf/2611.38136v1#page=70)

## Finite orbit weights

Let a finite group G act on a finite set X, fix a point x, and let T be a set of accepted targets. Each reachable target has exactly |Stab(x)| transporters. `accepted_count` and `normalized_count` prove

```text
#{g ∈ G : g·x ∈ T} = |T ∩ Orb(x)| · |Stab(x)|
#{g ∈ G : g·x ∈ T} / |G| = |T ∩ Orb(x)| / |Orb(x)|.
```

For a flag action, taking T = {x} gives the fraction fixing the flag. With the conjugation action and a test set T, the same formula counts accepted conjugates with uniform group mass. The calculations apply directly to the finite action supplied. Identifying that mass with a specified local Haar or quotient measure requires a separate comparison of groups, reduction, level, and measures.

## Replay

The package pins Lean 4.35.0 and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. To obtain dependencies for a fresh checkout, run `lake update` and `lake exe cache get`. Then run `lake build`, `lake env leanchecker LocalCartan`, and `lake env leanchecker LocalCartanAudit`.

The recorded run used an existing Lake environment with the same pinned mathlib. From this directory within that environment:

```sh
export LEAN_PATH=".:${LEAN_PATH}"
lean -j2 -DwarningAsError=true -o LocalCartan.olean LocalCartan.lean
leanchecker LocalCartan
lean -j2 -DwarningAsError=true -o LocalCartanAudit.olean LocalCartanAudit.lean
leanchecker LocalCartanAudit
sha256sum LocalCartanAudit.lean LocalCartan.lean
```

The two byte hashes and the axiom output for eight theorems and two explicit equivalences are in [REPLAY.txt](REPLAY.txt).
