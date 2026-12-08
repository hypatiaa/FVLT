# Reciprocal addresses and the integer Möbius band

At reference amplitude, the Factorial Oracle has shell radii \(1/q,1,q\) at \(\alpha=-1,0,1\). For a positive integer \(q\), multiplication by \(q^2\) takes the tooth \(q^{-1}u\) to \(qu\) with its complex phase intact. Inverting the radius takes \(1/q\) to the integer \(q\). The dyadic band \(X/2<q\le X\) reads as \([1/X,2/X)\) on the reciprocal axis. [Factorial Oracle formula](https://github.com/hypatiaa/factorial-oracle/blob/42b9a47e99ff9d88f7a219f44994d01258ff5eb4/FourierHelix.lean#L183-L224)

Lean verifies both endpoint inequalities, the phase-preserving scaling, and the equality of Möbius sums over a finite integer band and over its reciprocal addresses with the coefficient read at the recovered integer. The statement applies to the dyadic band filtered by \((q,6)=1\). The Scout replay uses Lean 4.33.1 with trust 0 and warnings as errors. All four exported theorems depend on the three standard Lean axioms. [Lean](IntegerReciprocalBand.lean) · [Scout replay](SCOUT_INTEGER_REPLAY.log)

The same reindexing preserves \(2\mu(q)\mu(r)\) on every pair. If \(H_Y(X)\) denotes the signed high-pair sum and \(C(Y)\) the low-pair density coefficient, the open independent estimate is the uniform upper bound

\[
H_Y(X)+XC(Y)\le C_\varepsilon X^{1+\varepsilon},\qquad Y=\lfloor X^{1/3}\rfloor,
\]

for every \(\varepsilon>0\) and all sufficiently large \(X\). The partition of the squared band and the low-pair counting bound reduce the square-root estimate to this upper bound. [Exact signed pair partition and bound transfer](https://github.com/hypatiaa/FVLT/blob/d3f7686dbfa05501da2c56ca9001f87791157077/Lean/projects/garcia-pair-count/GarciaBalance.lean#L153-L172)
