# Complementary signed blocks inside one Fourier class

[Lean](PrimeGram.lean) · [Nucleus replay](PrimeGram.log) · [Integer checks](gram148.py) · [Previous controls](PrimeCube.md)

The construction now uses actual Möbius signs throughout. The two chosen self-forms cancel exactly and their mutual interaction vanishes. Their interaction with the remaining sites survives. Uniform cancellation is open.

## Disjoint construction

On squarefree sites coprime to six in (n,√3 n], write [S,T] for the sum over S × T of μ(a)μ(b) times K, where K is one plus the indicator of 3n² < 2ab ≤ 4n². Write W(S)=[S,S]. Choose m sites per group in the following intervals in units of n, always open on the left and closed on the right.

    group   interval       site          sign
    A       1.05 to 1.06   prime          −1
    B       1.45 to 1.52   7 times prime  +1
    P       1.38 to 1.41   prime          −1

Optionally require all three groups to be 1 modulo q=3·2^j. For fixed q the classical prime number theorem in arithmetic progressions gives order n/log n sites in each interval, since the underlying prime in B must be 7 inverse modulo q. This is an external asymptotic observation. The finite result needs only equal counts. Use the first m in each sorted list with m the smallest count. If m=0 there is no determinant transfer.

In order A,B,P the block kernel is

    1 2 1
    2 1 1
    1 1 2

For example 1.45·1.38=2.001 excludes the upper boundary and 1.06·1.41=1.4946 misses the lower one. Put N=A∪B and d=2m². Then

    W(P)=d,   W(N)=−d,   [P,N]=0.

At every z with z^q=1, the signed pen over N is mz−mz=0 under the residue restriction. This holds simultaneously at all earlier conductors dividing q. The negative self-form survives because the product kernel distinguishes A from B. A separate reading by zone can still distinguish them.

## What is left after cancellation?

Let R be the complement of P∪N in the band. Set x=[P,R], y=[N,R], r=W(R). The total is W=r+2(x+y). This is one disjoint partition with each ordered pair accounted for once. The two determinant tests below evaluate that same identity. No endpoint receives additional matching credit, and runs at different conductors are alternative partitions that cannot be added.

The [candidate Weil inequality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Defs/Code.lean#L41-L49) motivates testing a global inequality with a controlled error. Ordinary positivity fails here since W(N)<0. Instead take each group against its full complement.

    D+ = d(r+2y−d)−x²  =  dW−(x+d)²
    D− = −d(r+2x+d)−y² = −dW−(y−d)²

If both determinants are at least −Cnd for one fixed C, then

    −Cn+(x+d)²/d ≤ W ≤ Cn−(y−d)²/d.

This transfer does not assume the desired estimate, the principal window, RH or GRH. Neither determinant estimate is proved. They demand extra control of the full-band projections [P,V]=x+d and [N,V]=y−d. Their squared sum must be at most 2Cnd. For unrestricted scalar data x=y=r=0 gives W=0 but both determinants equal −d², so the extra demand can be substantial. This example makes no assertion about actual Möbius sites.

## Reproduction

Run python gram148.py beside [omegaLocal.py](omegaLocal.py). The program checks both self-forms, the zero mutual term, the total by direct prefix sums, and both determinant identities. At n=1,000,000 the original W is −115046. The final script column is a floating display of max(0,−D+,−D−)/(nd). All identities use integers.

    q       m         x        y        r            D+           D−
    all   698   −872986   902487  −174048 −122388164852 106929112527
    3     346   −189106   203125  −143084  −30078400148  26227495623
    6     346   −189106   203125  −143084  −30078400148  26227495623
    12    170    −32941    40681  −130526   −7267628681   6356598639
    24     82     −1332     5140  −122662   −1693936064   1478115744
    48     40      2678     −865  −118672    −402698084    351622975
    96     19      2098     −960  −117322     −91015612     80234088

At q=96 the exact cancellation of +722 and −722 leaves −117322+2(2098−960)=−115046. These runs measure no uniform constant.

Lean and leanchecker on Nucleus verified the kernel layout, the finite sums under the stated sign and size hypotheses, phase equality, the disjoint decomposition, and the conditional transfer and cost. Site enumeration and embeddings into the prime intervals are separate from the Lean claims. The next test is to bound the two projections via sums of signed moving intervals, tracking the loss from averaging over the prime sites.
