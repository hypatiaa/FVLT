# The principal window and the García denominator band

`JoinedPrincipalGarcia.lean` uses Alpöge's principal automorphic window
through the FVLT fixed-character transfer. Its Mertens theorem supplies
the forward input of `erh_at_rat_iff_mertens` and the resulting rational ERH
statement supplies the `B = 6` prime-torus energy bound. The use of ordinary
RH within the rational equivalence is fed by that proven Mertens bound.

The integer endpoint uses the exact equality of the real-cutoff crystal
band at `X = N` with the natural García band. The Big-O bound transfers
to natural cutoffs. To cover the finite initial range too, the proof adds
the sum of the absolute values of that initial range to its constant.
The signed-cofactor bound then follows by the Möbius–von Mangoldt identity
and Abel equivalence. The García pair-count error turns the same band bound
into a bound on the larger-ratio residual.

## Exact integer inversion

`IntegerReciprocalBand.lean` checks the inversion of each positive integer
address and the reversal of the half-open endpoints. For `X > 0`,
the band `(X/2, X]` on the integer side has reciprocal addresses in
`[1/X, 2/X)`. It recovers the integer Möbius coefficients at those
addresses and proves the radius change preserves a fixed complex phase.
`ReciprocalGarciaBand.lean` applies this reindexing to the actual
coprime-to-six band, independently of the principal window.

## The independent estimate

For `Y = ⌊X^(1/3)⌋`, let `H_Y(X)` be the signed sum over off-diagonal
denominator pairs with reduced height greater than `Y`, and `C(Y)` the
low-pair density coefficient. The finite counting proof and splitting
identity leave the signed remainder `H_Y(X) + X C(Y)`. A uniform upper
bound of order `X^(1+ε)` on this remainder for every `ε > 0` gives the
desired band bound. The principal-window route supplies a two-sided bound.
An independent argument from the supercharacter and Möbius signs still
has to bound that remainder. Reciprocal reindexing preserves every term
and therefore preserves this obligation at every cutoff.
