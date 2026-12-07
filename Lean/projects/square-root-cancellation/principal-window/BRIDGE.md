# Transferring Alpöge’s automorphic bound to the FVLT band

## The verified route

Alpöge’s nonvanishing result `allChi` already supplies the FVLT square-root estimate through the replayed `allChiVCancellation_holds`. Lean identifies the two `EveryCharacter` statements by definitional equality and applies the FVLT converse to the imported theorem. Its modulus-one specialization is `vCancellation_holds`. The band-to-Mertens theorem and coherent-energy characterization then bound the full coherent energy for each fixed shell B ≥ 1. [Joint Lean composition](https://github.com/hypatiaa/FVLT/blob/8370e7a4e1fb87caf50404b767b7d9af6c3eec19/Lean/projects/farey-joint-433/Compose.lean#L17) · [Coherent-energy bridge](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#est?node=piff)

## A sufficient direct comparison before zero exclusion

Write

```text
V(X) = ∑_{X/2 < n ≤ X, gcd(n,6)=1} μ(n)
G_Λ(x) = Λ.Gm x
```

The exact `core_gm` output is `G_Λ(x) ≤ x^(1/2 + (eD + eL + 7)εA)`, for sufficiently large x and the stated `EAtH` and `CoreAtH` on the same host, with the parameters fixed before the threshold. `Gm` is a real combination of Chebyshev errors for the specified level. Its bound is one-sided. [Level definition](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ExplicitFormulaErrorOfHostConditions.lean#L38) · [Exact core estimate](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicArithmetic/PrimitiveCosets/CoreGm.lean#L12)

**Proposed lemma, open.** For every η > 0 there exist C > 0, A ≥ 1, X₀ ≥ 1, and one fixed level Λ and native parameter tuple `(eD,eL,K,cHH,eK,C_host,εA)` with εA > 0 and `(eD+eL+7)εA ≤ η`, such that for every integer X ≥ X₀ there is a scale x with X ≤ x ≤ AX and a frame, host, and finite test set satisfying both `EAtH` and `CoreAtH` at x for these fixed inputs. At that same x prove

```text
|V(X)| ≤ C X^η (1 + max(0, G_Λ(x))).
```

X₀ may be enlarged to the threshold for the fixed tuple in `core_gm`. A fixed finite family of levels and parameter tuples also works by taking the maximum of their thresholds. The absolute value asks for both signs of the Möbius sum. Taking the positive part of G_Λ uses exactly the available one-sided upper bound. A constructive proof needs an arithmetic relation between the Möbius band and the host counts, with bounded loss in scale and normalization.

For X ≥ X₀, substitution gives

```text
|V(X)| ≤ C X^η (1 + (AX)^(1/2+η))
       ≤ C(1 + A^(1/2+η)) X^(1/2+2η).
```

Take η = ε/2 for the desired `X^(1/2+ε)` bound. The finite initial range can be absorbed into the constant. Dyadic summation gives the prime-to-six prefix S₆(X) = Σⱼ V(X/2ʲ). The identity M(X) = S₆(X) − S₆(X/2) − S₆(X/3) + S₆(X/6) then restores all squarefree terms. This is `mertensCancellation_of_VCancellation` in Lean. The theorem `coherent_energy_growth_iff_natural_mertens` then gives the energy growth bound at every fixed shell. A direct proof of this new comparison could use the native bound before its analytic passage to zero exclusion.

## What is still needed

The native windows suffice for Alpöge’s analytic zero-free inference. A comparison at each FVLT cutoff also needs its own scale coverage or an explicit interpolation estimate. The finite Gauss-pen equality identifies the two transforms on the same input. It supplies no comparison between the arithmetic coefficients on the two sides. At n = 35 the von Mangoldt weight is zero while μ(35) = +1, and 35 occurs in the coprime-to-six band at X = 35. A pointwise identification of the weights therefore fails even on the exact support of V.
