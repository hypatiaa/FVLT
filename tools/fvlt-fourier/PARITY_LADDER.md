# One operator on the FVLT one-particle ladder

Use `VirasoroReadout` with `{"mode":"parity_ladder","cutoff":6,"label":6,"even":"1/4","odd":"1/8"}`. The cutoff includes energies 1 through K. Inspectors return exact fractions in the polynomial basis. Squared operator errors use the Hilbert norm. Set either coupling to zero to see which levels remain reachable. Both selectors need nonzero couplings.

## What changing the original coupling buys

On the one-particle sector let S = L₁(1+L₀)⁻¹ and U = L₂(1+L₀)⁻¹. On X_E they lower the energy by one and two respectively with coefficient E/(E+1), dropping outputs below energy one. Put B = U + S C, where C is diagonal with entry c_E. A nonzero one-step coefficient at every energy above one gives a triangular cyclic basis from X_K at each finite cutoff.

The four-step coefficient in a polynomial in B only receives contributions from powers two, three and four. In the normalized basis u_E = X_E/√E each of the untwisted step weights tends to one. The three length-three paths drop 112, 121 and 211. Their limiting sum is c_E c_(E−1) + c_E c_(E−3) + c_(E−2) c_(E−3), evaluated on each residue class of E.

| Input couplings by residue, starting at residue zero | Limit of the four-step coefficient in B³, even E | Odd E |
| --- | ---: | ---: |
| a, b (period two) | 3ab | 3ab |
| a, b, −a, −b (period four) | −ab | +ab |

B² has limiting four-step coefficient 1 in either case. Thus (B² − B³/(ab))/2 has limiting four-step coefficient 1 on even inputs and 0 on odd inputs in the period-four model. Other output labels still occur. For fixed period-four B with ab ≠ 0, the target C₀ = S⁴ P_even does not commute with B. On odd input u₇ the term C₀ B u₇ is nonzero while B C₀ u₇ vanishes. Since every polynomial in B commutes with B, the distance from C₀ to these polynomials is at least ‖[B,C₀]‖/(2‖B‖) on every cutoff containing u₇. The four-step contrast is a measurement within the output.

## A parity tag gives a uniform operator bound

Use the same ladder and set Z X_E = (−1)^E X_E. Take C with real rational entries a on even energies and b on odd energies, A = S C, and **T = Z + A**. This changes the generator. The only operator used to evaluate the selectors is T. Since Z² = I and ZA + AZ = 0, we have T² − I = A². Four lowering steps encounter both couplings twice, so A⁴ = (ab)² S⁴. For P_± = (I ± Z)/2 the resulting degree-five polynomials are

$$
G_\pm(T)=\frac{(T^2-I)^2(I\pm T)}{2(ab)^2}
        =S^4P_\pm\ \pm\ \tfrac12 S^4 A.
$$

G₊ + G₋ equals S⁴ exactly. Each selector misses its target by a single five-step shift. The normalized weight of S from u_E to u_(E−1) is √(E(E−1))/(E+1), so ‖S‖ ≤ 1. With M = max(|a|,|b|), each error is at most M/2 for **every cutoff and on the infinite ladder**. Its infinite-ladder norm is exactly M/2 because along either parity the product of five shift weights tends to one. For prescribed scalars α and β the combined error is |α−β| M/2 on the infinite ladder. For nonzero fixed couplings this is an approximation scheme. To meet a smaller prescribed tolerance, choose smaller nonzero couplings before constructing T. The polynomial coefficients then grow as 1/(ab)².

For the unit input u_E the squared Hilbert column error is
$$
\frac{c_E^2}{4}\left(\frac{E-4}{E+1}\right)^2\frac{E-5}{E}
$$
for E ≥ 6, and vanishes below. Taking the largest value through K gives the exact squared cutoff norm because different inputs leak into orthogonal output bins.

For the default input, G₊X₆ = (3/7)X₂ + (1/28)X₁, and G₋X₆ = −(1/28)X₁. The desired four-step term survives in the even selector. Both leakage terms cancel when added.

## What Reach means here

From X_E, applying T − (−1)^E I gives exactly c_E E/(E+1) X_(E−1). Iteration proves cyclicity from X_K at every cutoff when ab ≠ 0. The resulting X₁ coefficient is 2/(K+1) times the product of the couplings at energies 2 through K. For the default couplings this decays exponentially. A rank certificate supplies no cutoff-independent lower bound on the size of a transition.

Lemma 3.2(b) in the paper controls a pairing for **every admissible pair** of vectors with specified endpoint-slot mass, using a norm-bounded element of the square ideal. Its Split clause treats independent elements of the previous block’s square ideal in two endpoint slots, with error controlled by the perturbation budget. In FVLT the two targets here are multiples of the same four-step shift on complementary parity sectors. If even and odd substitute for the two endpoint slots, the unit input u₂ and test vector u₃ have zero pairing for every polynomial in T. The initial two-energy subspace is invariant. Building a tower with the paper’s Reach and Split requires additional operators at successive stages, compatible embeddings, norm budgets and witness estimates. [Anthropic, Lemma 3.2](https://hexagonmath.org/pdf/2612.00240v1#page=2)

## Verification

[ParityLadder.lean](ParityLadder.lean) proves recovery of the squared coupling, both selector identities in a ring, parity anticommutation for an adjacent weighted shift, four-step parity cancellation, the four-cycle path identity, a squared-column bound, and the downward finite-ladder span argument. The passage to the infinite operator norm and asymptotic path limits above is a written argument.

Nucleus strictly replayed the module with Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The checker reported 22 audited constants, no partial or unsafe constants, and zero failures. Nine named theorem axiom checks used only standard axioms. Source SHA-256 is `3af096a2707e1cf1b14f264c294a541a1105affb0961003599ad4cf16342ab12`. The target replay receipt SHA-256 is `f4e9c3c40f34def91250d221d8e6cd6bec2752e032b9c8e5d31cc8425a7566b0`. The checker used pinned dependency artifacts.
