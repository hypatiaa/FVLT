# Interval-union recurrence on the actual Möbius band

6 December 2026. Scout, Lean 4.35.0, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The computation and the
Lean theorems use no RH or GRH assumptions.

## From the band to the recurrence

The segmented sieve factors the squarefree denominators coprime to six in
`(X/2, X]`. It uses the parity of the global support count to preserve the
original adjacent pairing at the left endpoint. Two equal Möbius signs yield
a shell of weight ±2. Opposite signs cancel. For a pair `q,r` its center is
`√(qr)` and its primitive rank is `ω(q) + ω(r) − 2ω(gcd(q,r))`. The sieve
rebuilds the specified interior and its distinct neighbors. It pays exterior
rank-8 demand first with the available rank-8 supply. It then exports the
pooled rank-6 and unpaid rank-8 demand, strip flags, and free rank-6 supply.
The band endpoints and the radius exclusions are those of the saved cut.

The Lean executable reads the ordered products and recomputes every left and
right neighbor prefix index from them at radius `1151√X/1000`. It rejects a
mismatch. For smaller and larger products `a,b`, its distance test for
`R² = num/den` is `max(0, (b−a)den−num)² ≤ 4a·den·num`. The scan similarly
uses the doubled radius to compute the compatible prefix and block resets.
`first_atEndpoint`, `advance_atEndpoint`, and `finish_atEndpoint` prove
that the executable step gives the maxima and prefix transitions in the
abstract proof. The source checker audits those theorems. The sieve, arithmetic
indices, data parsing, cut selection, and full-graph witness come from the
finite replay. Lean does not prove the segmented sieve correct.

| Cutoff and interior | Unrestricted maximum | Strip-required maximum | Interior excess | Interior + unrestricted | Full-graph allowance |
| --- | ---: | ---: | ---: | ---: | ---: |
| 259,573,633, saved interior | 0 | −272 | 3,001 | 3,001 | 3,926 |
| 259,573,633, two anchors | 81 | 81 | −2,720 | −2,639 | 3,926 |
| 500,000,000, two anchors | 97 | 97 | −3,774 | −3,677 | 5,470 |

The unrestricted state admits the empty union. In the first row the best
strip witness has 14 positives and 286 distinct negatives. In the second,
433 positives have 352 negatives. In the third, 823 strip positives and
8 deeper positives have 734 distinct neighbors in all. Charging the interior
once absorbs both positive exterior deficits. [Tight-cut two-anchor ledger](259573633.anchors.ledger) · [500-million ledger](500000000.anchors.ledger)

Scout ran the Lean executable through all 6,237,111 demand rows in the
three streams. All neighbor indices and all six maxima agreed with the
segmented C++ replay. The three step theorems passed `leanchecker` with
only the standard Lean axioms. The retrieved source and profile hashes
match the receipt. [Lean source](IntervalUnionBand.lean) · [Scout log](SCOUT_BAND_LEAN.log)

## The uniform inequality

For the whole transport graph write `δ₃(X) = max_A (|A| − |N₃(A)|)`, with
`A` ranging over subsets of positive shells. If `P,N` are the positive and
negative shell totals and `B` the signed boundary, then
`V(X) = 2(P−N)+B` and the optimum unmatched weight is
`2(N−P)+4δ₃(X)+|B|`. At the tight cutoff the whole graph has
`δ₃ = 3,031`, `V = −406`, and residual `12,530 ≤ 16,111`, from the
existing full-graph checkpoint. The 3,001 in the table is the charge for the
saved interior and the particular exterior pool, whose count excludes
other demand such as the collars. A direct count in the full-graph witness
finds 198 selected positives outside the fixed core and 168 additional
distinct negatives after removing the core's neighbors. The resulting
charge of 30 accounts for the difference between 3,001 and 3,031.
[Saved-cut counts](259573633.saved.ledger)

The tested fixed-budget transport claim needs

\[
\delta_3(X)\le
\left\lfloor
\frac{\lfloor\sqrt X\rfloor-2(N-P)-|B|}{4}
\right\rfloor
\]

at every cutoff. A square-root-with-ε result can instead use a budget
\(C_\varepsilon X^{1/2+\varepsilon}\). One route to the graph bound would
control each admissible interior's charge plus the exact exterior maximum
and a correction for demand excluded from that pool. The 81 and 97 rule
out a rule that every strip supplies all its positives in isolation.
The ordered scan evaluates the best union for a given interior. The
missing estimate is an arithmetic bound uniform in both the interior and
the cutoff, including the remaining demand. Overlapping neighborhoods must
be counted once and the interior credit can be used only once.
[Full-graph tight point profile](259573633.profile.tsv)

## What Alpöge supplies at the analogous point

`ch_top` identifies its weighted von Mangoldt excess `gapA` with
`ASK − Main` and calls `each_unit_bound_statement`. In the latter
argument `s_lower5` combines DIV, Count5, and the quotient-slope bounds
on the same lattice data. DIV supplies the term involving the level
`log T`, and Count5 bounds that level from below in terms of the lift
weights. `Ga_bound5` brings in the other side of the comparison via
`SlopeIneq` and bounds its frame errors with `HHBound`. The main-term
identity then bounds the prime gain above by its main term plus explicit
losses. `ch_core` uses the per-shift bound and its scale conditions in
the character-average step. Alpöge describes the theta-lift chain of
length about √X as the source of multiplicity.
[Pinned `ch_top`](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChTop.lean#L35)
· [Pinned slope comparison](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean#L104)
· [Alpöge's description](https://alpo.ge/remark.pdf#page=1)

The feature to recover on our side is a second, independently bounded
quantity tied to the **same** signed excess. A family of Möbius cuts or
copies of the recurrence supplies multiplicity only if their joint cost
can be bounded independently of the excess. The local positive/negative
counts and exact maximization supply no such common bound. A transfer
would need a sign- and weight-preserving identity linking those counts to
that independently bounded quantity, including the band boundary. This
comparison reads the pinned proof bodies at the named junctions. It does
not use Alpöge's final RH result in the band replay.

## Reproduce on Scout

Build the base Lean modules with `bash replay.sh`. The C++ exporter and both witness profiles are included here. The three full streams are regenerated below.

In the Scout replay directory, with the Scout v36 dependencies in `LEAN_PATH`
as in `replay.sh`, run

```sh
"$HOME/sage-network-platform/env/bin/g++" -O3 -std=c++20 band-export.cpp -o band-export
HALL_BAND_STREAM=259573633.saved.band ./band-export 259573633.profile.tsv policy3 > 259573633.saved.ledger
HALL_TWO_ANCHORS=1 HALL_BAND_STREAM=259573633.anchors.band ./band-export 259573633.profile.tsv policy3 > 259573633.anchors.ledger
HALL_TWO_ANCHORS=1 HALL_BAND_STREAM=500000000.anchors.band ./band-export 500000000.profile.tsv policy3 > 500000000.anchors.ledger
lean -j1 -DwarningAsError=true -t0 -o IntervalUnionBand.olean IntervalUnionBand.lean
leanchecker IntervalUnionBand
lean -j1 -DwarningAsError=true -t0 --run IntervalUnionBand.lean \
  259573633.saved.band 259573633.anchors.band 500000000.anchors.band
```
