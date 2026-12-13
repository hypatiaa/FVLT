# What finite observations determine

Let C be the set of functions from the primes to Booleans, with the product topology of discrete Boolean coordinates. Write D for the image of the positive squarefree integers under their prime-divisibility bits. The number 1 is included.

For a collection X in C and a finite set of primes S, the observation is the **set of patterns** realized by members of X on S. It records neither witness identity nor multiplicity. All statements below quantify over every finite S, including the empty window.

## The exact information retained

For arbitrary collections X and Y, Lean proves

$$
(\forall S\text{ finite},\;\pi_S(X)=\pi_S(Y))
\iff \overline X=\overline Y.
$$

A pattern observed at a point of the closure already occurs in the original collection, because the pattern defines an open neighborhood. Conversely, if every finite restriction of a point occurs, choose witnesses on the primes below each successive natural-number cutoff. Each coordinate eventually agrees forever, giving convergence to that point.

Two individual points can always be distinguished if they differ, by inspecting one differing coordinate. The ambiguity for collections is about quantifier order. A possibly different witness for every finite window does not guarantee a single member of X matching all windows. If X and Y are closed, their complete finite pattern records determine whether X equals Y.

## What changes when limits must be kept

Each X containing D realizes every finite pattern. For a point x of C, form

$$
a_n=\prod_{p<n,\;x(p)=1}p.
$$

This is an ordinary squarefree positive integer for each n. The empty product is 1. Each stage divides the next. At a prime p the divisibility bit agrees with x(p) at every stage n greater than p. Thus the bit vectors converge to x. This does not require convergence of the integers in the usual real metric.

It follows that one round of sequence limits already gives C. For D contained in X the following are equivalent.

- X contains the limits of all convergent sequences of squarefree bit vectors in X whose integers form a divisibility chain.
- X is sequentially closed in C.
- X is closed in C.
- X equals C.

For any proper such X, choosing a missing point gives a sequence in X converging outside X. For example, choose the all-true point and X equal to D. The successive products of all primes below the cutoff give the required sequence. No positive integer has all prime bits set.

The assumption D contained in X matters for the chain criterion. A singleton is closed and need not be the whole cube. The family D itself is countable and dense. It does not satisfy the limit requirement. Finite observation alone does not impose that requirement.

## Scope

These statements neither decide CH nor rule out sets of intermediate cardinality. They identify the unique closed collection with the full finite pattern record. Its cardinality is the continuum, whether or not the continuum equals aleph one. No logarithm-independence assumption or external transcendence proof is used.

## Lean declaration guide

All names are in FVLT.PrimeBoundary.

| File | Declarations |
|---|---|
| [FiniteObservation.lean](FVLT/FiniteObservation.lean) | realize, all_patterns, intermediate_agreement, same_patterns_different_sizes |
| [FiniteObservation.lean](FVLT/FiniteObservation.lean) | patterns_closure, closure_iff_observations, observations_iff_closure, closed_identifiable |
| [ObservationLimits.lean](FVLT/ObservationLimits.lean) | stage_bit, stage_dvd, stage_limit, escaping_chain |
| [ObservationLimits.lean](FVLT/ObservationLimits.lean) | chain_limits_iff_full, seqClosure_full, seqClosed_iff_full, closed_iff_full, cardinal_of_chain_limits |

The formal equalities and implications were checked with Mathlib. The examples and interpretation above explain their meaning.
