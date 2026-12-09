# Lean audit of the December handoffs

## García and Gearbox

The unconditional García source in #2543 was already public at FVLT commit `324b2b7c730899372681b6d7631fd167a28f0697`. Its SHA-256 matches the handoff and the independent replay. The fresh Scout run compiled that exact source and the Parseval extension sequentially with Lean 4.33.1, `--trust=0`, and warnings as errors. Kernel replay passed both modules. The 18 inspected declarations use only standard Lean axioms. See the [García receipt](../garcia-superchar-parseval/INDEPENDENT_REPLAY.log) and the existing [García balance dependencies](../garcia-pair-count/).

Lean proves the unit-superclass residual equals the square of the signed band sum. It also proves the equivalence between a uniform bound on that residual and a uniform upper bound on the centered high-pair sum at cube-root height. The bound for this independent route remains open. The earlier fixed-height sign and finite computations supply different statements with different quantifiers.

The Scout run replayed the three existing Gearbox modules and both extensions from #2547 with Lean 4.35.0, `--trust=0`, and warnings as errors. The existing files under `gearbox-gauss/at-720` are byte-identical to the replay inputs. All 37 printed axiom checks use only standard Lean axioms. See the [Gearbox receipt](../gearbox-gauss/general/INDEPENDENT_REPLAY.log). The even-size Gauss evaluation and finite Weyl covariance give the scalar sign on every factorial shell `k!` for `k ≥ 2`. The physical double-cover identification and the intertwiner into the automorphic lattice remain open.

## Marked partitions and the Brox–Liu comparison

In #2546, the marked projective coordinates distinguish three prime channels. For a primitive positive sum `a+b=c`, the determinants against `0`, `1`, and `∞` are `a`, `-b`, and `-c`. The common product retains the total prime exponents. The marked triple also records which entry carries each prime. For a squarefree product of `r` primes there are `3^r` allocations to three labeled channels before imposing the additive constraint. Empty channels are allowed.

The [Lean collision witness](MarkedProductPartitions.lean) checks two primitive triples of product 30 and proves that no function of the product alone can recover the prime-3 channel of every primitive sum. It also checks that the repeated split `3+3=6` reduces to `1+1=2` on dividing the three entries by their common factor `3`. See the [Lean 4.35.0 receipt](REPLAY.log).

Brox and Liu each compare upper and lower covolume information and a multiplicity on a shared object. The objects in the comparisons differ. The elementary marked partition result supplies neither Liu’s common automorphic datum nor the independent signed Möbius estimate. Elliptic reduction at 2 requires its own local data.

## Triage of the archived work

- The García–Prime Torus–Alpöge bridge from #2536 is already pinned at FVLT commit `355173690b06890629dfb0c1424af4f6fe2ba82c`. The current atlas contains the related theorem readings and return-to-overview behavior from #2537–2539.
- The García endpoint probe and recovery adapters duplicate or inspect the already published joined route. `GarciaWindowAdapter` takes the cancellation input explicitly, and `KernelJoin` is audit tooling. The [published joined route](../garcia-principal-join/) remains the source for the principal-window proof.
- [ERHBridgeCheck](../garcia-principal-join/ported/ERHBridgeCheck.lean) passed a new Lean 4.35.0 replay against the FVLT definition-only `ExtendedRiemannHypothesis` module. The implication takes the ERH statement as a premise and specializes it to the rational field. The replay uses only standard axioms. The broader statements-only archive stays archived.
- WO-A3 has a prior 23-module Scout receipt and a dedicated review work order. Its mod-12 character-window bounds, R5 estimates, and rosette positivity remain open. The package stays in the review archive.
