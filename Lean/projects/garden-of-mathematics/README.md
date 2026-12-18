# The Garden of Mathematics · Proof companion
17 December 2026 · [Play the Garden](https://hypatiaa.github.io/FVLT/garden/)

Two 18-step walks visit the same room-to-room edges with the same multiplicities. Both finish in room 1. One is equivalent to staying home. The other needs eight side crossings. For **every** fixed symmetric real edge cost the two bills agree. A decoder given the final room and this bill cannot always recover even the integer witness used to separate their lifts. See [Comparison.lean](Comparison.lean), especially `no_decoder`.

## Where the proofs live

| Puzzle | Lean result |
|---|---|
| [1 · Rooms](https://hypatiaa.github.io/FVLT/garden/) | [Play](Play.lean) checks the divisor lists for 720, 900, 30, and 1001, and the two ways to reach 6. [Garden](Garden.lean), carried over unchanged from the 900 diversity study, proves the four-room collision, the missing move answer, and the two-bit decoder. |
| [2 · Square](https://hypatiaa.github.io/FVLT/garden/square.html) | [Wires](Wires.lean) proves ranks 1 and 2 for the displayed same-side and crossing matrices over ℚ and rank 3 for their block sum. The squared gap between combined and separate scores factors as (√(ad) − √(cb))². [Geometry](Geometry.lean) proves the strict and tied cases. |
| [3 · Shadow](https://hypatiaa.github.io/FVLT/garden/shadow.html) | Play checks both routes from 18 to 30, squared distance 2, and the exact phase collision. Geometry checks the projection identity and the two lamp settings. Wires compares direct and two-step cost for any positive bit count. |
| [4 · Farey wires](https://hypatiaa.github.io/FVLT/garden/twist.html) | Play proves determinant preservation under mediant insertion and checks the 63 displayed triples with rational cut comparisons. Geometry proves the chord formula and its period given the unit determinant gap. Comparison proves the sliding-plane split at twist 2. |
| [5 · Sheet](https://hypatiaa.github.io/FVLT/garden/sheet.html) | Geometry differentiates a general parametrized path to derive the metric. The orange wire has squared lengths 1/10, 1/2, 1/10 at twists 0, 5, 10. Comparison proves that a continuous-height journey on the positive sheet at twist 10 must accumulate at least 7/10 of horizontal variation, exceeding the flat chord √(1/10). |
| [6 · Home](https://hypatiaa.github.io/FVLT/garden/home.html?v=fa125a6#twins) | [Walker](Walker.lean) proves word reduction sound in every action satisfying the mirror laws, checks the legal twins and proves permutation of the edge lists. [Certificate](Certificate.lean) checks a 35-state action. [Returns](Returns.lean) regenerates the 46 moves and proves the exact minima of 8 and 20. |

## Why twenty is sharp

At tick t the center and its eastern neighbor occupy bits t and t+1. Starting with row 1, the bit recurrence and alternating turn rule in `generate` reproduce the 46 recorded switches. The early prefixes of lengths 4, 8, and 12 return to room 1 and reduce to the empty word.

For the last return the reducer supplies a 20-letter representative. To exclude every shorter word we use an independent finite action. Every switch is involutive and adjacent switches commute. The height starts at 0 in state 34 and rises by at most one per switch. The recorded word reaches height 20. Every word equivalent under the presentation must do so too. The table construction is outside the trusted argument. Lean checks the entries against all the required laws. The action uses a right fold, so the certificate follows the word in reverse from its selected state.

These distances count generator crossings in the reflection presentation. They do not certify the decimal Poincaré distances or a geometric realization theorem. The Rule 30 result concerns one finite walk.

## What remains open in this package

- Certification of the numerical geodesic solver, its error bounds, and the rendered disk coordinates.
- A formal isometry or faithful geometric realization of the abstract tiling, including CAT curvature comparisons.
- An all-time equivalence between the bit generator and the infinite cellular automaton. No claim of aperiodicity.
- The general Gaussian-cut tensor argument and the full FVLT theory lie outside these six finite games.

## Replay

[Scout receipt](replay.txt) records the source hashes, module replay, and selected axiom reports. Lean 4.35.0 with Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Scout compiled the files directly using the existing Mathlib cache and ran leanchecker on each module with its imports. The Lake configuration is provided for a fresh checkout. In a shell with elan installed run

```sh
lake update
lake exe cache get
lake build
for m in Garden Play Walker Certificate Returns Geometry Comparison Wires
do
  lake env leanchecker -v "$m" || exit 1
done
```

The recorded-distance proof uses propext and Quot.sound. The integer eight-crossing proof and the real-valued cost comparison also report Classical.choice. No numerical browser calculation serves as a Lean proof.

## Rule 30 and route clocks · 18 December 2026

[Encoding](Rule30Encoding.lean) relates row bits to the cell rule. [Generation](Rule30Generate.lean) transfers the finite walk certificate to the single-seed specification. [Regression](Rule30Regression.lean) checks small examples. [Replay script](verify-clock.ps1) and [kernel receipt](clock-replay.txt) cover this extension and its three local imports. The [route clock](../route-clock/README.md) is a separate prime-step experiment.
