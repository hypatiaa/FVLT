# What a diagonal positivity argument pays

[Lean](LiftCost.lean) · [Nucleus replay](LiftCost.log) · [Integer test](lift140.py) · [Shifted grid](TwinSine.md) · [Candidate Weil comparison](WeilMasks.md)

The shifted grid leaves a common signed term. Test the cost of controlling that term by positivity on the original coordinates. A positive semidefinite form on a larger real space stays positive semidefinite when pulled back along a linear lift. This tests lifts whose pullback is the strip kernel plus an endpoint diagonal and a constant mode. It does not test all lifts or invoke a Weil criterion.

## A direction missed by the total

Let K(a,b)=1+[3n²<2ab≤4n²]. On squarefree sites coprime to six take m distinct sites from each of (n,1.1n] and (1.5n,1.6n]. They lie in the original band. Inside each interval K=1. Across them K=2. For signed sums X,Y the exact restricted response is

    Q = X² + 4XY + Y² = (3/2)(X+Y)² − (1/2)(X−Y)².

The balanced test +1 in the first interval and −1 in the second kills every correction c(X+Y)², leaving −2m². Thus positivity of D+K+cJ for every vector requires a diagonal sum of at least 2m² on these sites. Every actual squarefree Möbius sign pays this same diagonal sum. For a nonnegative diagonal on the full band the bill can only grow. Even two-sided domination needs this one side. The test vector challenges the proposed universal inequality, not the Möbius estimate itself.

The scale follows by elementary counting (hand argument). Each interval of length L=n/10 has at least L/3−2 sites coprime to six. Removing all multiples of squares of integers from 5 to floor(sqrt(1.6n)) loses at most L(1/25+1/5)+sqrt(1.6n) by the integral test. Hence both intervals have at least 7n/750−2−sqrt(1.6n) eligible sites. Taking the smaller count gives m of linear order. No endpoint is duplicated in this test. The quadratic expansion sums ordered interactions, without treating them as an endpoint matching.

## Correlated alternative

Lean proves |Q| ≤ 3(X²+Y²). The spectral absolute value on these two directions gives the still sharper positive majorant (3/2)(X+Y)²+(1/2)(X−Y)² by the triangle inequality. Those bounds retain information destroyed by diagonal pricing. They require quantitative signed sums, and other blocks interact. No uniform estimate for those sums or simultaneous allocation across the whole band is inferred.

First m eligible sites in increasing order in each interval, exact integers.

    n        m       X    Y        Q       floor on D    3(X²+Y²)
    900      27      1    3       22             1458          30
    2000     59     −1    5        6             6962          78
    10000    300     8  −20     −176           180000        1392
    100000   3038   36  −20    −1184         18458888        5088

These are restrictions of W, not whole-band values. Lean verifies the finite kernel blocks, signed compression, diagonal lower bound and correlated inequality. Density, lift interpretation and comparison with arithmetic are hand deductions. No original bound, principal window, RH or GRH is used. The independent uniform bound for W remains open.
