# Integer inversion and the signed García high pairs

Write \(V(X)=\sum_{X/2<q\le X,\,(q,6)=1}\mu(q)\), and take \(Y=\lfloor X^{1/3}\rfloor\). The two-order high-pair sum \(H_Y(X)\) includes the off-diagonal pairs whose reduced height exceeds \(Y\). The target is the uniform upper bound \(H_Y(X)+XC(Y)\le K_\varepsilon X^{1+\varepsilon}\), with \(C(Y)\) the García low-pair density coefficient. This calculation uses integer Möbius signs and elementary counting.

## Group the inverse before estimating

For \(k\) squarefree and coprime to six, put
\[
F_k(z)=\sum_{X/(2k)<m\le \min(X/k,z),\,(m,6k)=1}\mu(m).
\]
Writing \(k=d\ell\), the exact high-pair inversion is
\[
H_Y(X)=\sum_k\sum_{\ell\mid k}\mu(\ell)
\left(F_k(X/k)^2-F_k(Y/\ell)^2\right).
\]
For the first square at a fixed \(k>1\), the coefficient is \(\sum_{\ell\mid k}\mu(\ell)=0\). At \(k=1\) the coefficient is one, and the square equals \(V(X)^2\). This gives the exact decomposition
\[
H_Y(X)=V(X)^2-T_Y(X),\qquad
T_Y(X)=\sum_k\sum_{\ell\mid k}\mu(\ell)F_k(Y/\ell)^2.
\]
The second square can contribute only if the interval is nonempty. A positive integer \(m\) in that interval satisfies \(X/(2d\ell)<m\le Y/\ell\), hence \(d>X/(2Y)\). In particular the surviving square at \(d=\ell=1\) has no truncated contribution at the cube-root cutoff.

Expanding the truncated square and doing the \(\ell\)-sum recovers the exact low pairs and diagonal, so \(T_Y=Q+L_Y\). Here \(Q\) is the squarefree band count and \(L_Y\) is the two-order low-pair sum. The existing cube-root count gives \(L_Y-XC(Y)=O_\varepsilon(X^{1+\varepsilon})\) and \(0\le Q\le X\), so
\[
H_Y+XC(Y)=V(X)^2-Q(X)+[XC(Y)-L_Y(X)].
\]
An upper bound with the required exponent still needs control of \(V(X)^2\). Bounding the other inversion cells and the centering error cannot supply that bound through this identity alone. The square at \(d=\ell=1\) is the first remaining term after exact cancellation of the full squares.

## Independent finite checks

`measure.py` builds the Möbius table with prime sign changes and prime-square zeroing. It checks the actual finite rational scalar inverse and its band analogue at every \(n\le160\), including the identity \(A(n)=\sum_{j\ge0}S_6(\lfloor n/3^j\rfloor)\), with \(A(n)=\sum_{(k,6)=1,k\le n}V(\lfloor n/k\rfloor)/k\). For each measured \(X\), it also recovers the coprime band from ordinary integer prefixes via the elementary Euler-factor inverse
\[
M_6(n)=\sum_{2^a3^b\le n}M(\lfloor n/(2^a3^b)\rfloor),\qquad V(X)=M_6(X)-M_6(\lfloor X/2\rfloor).
\]

The large-row numerical check computes the truncated squares by first expanding each \(\ell\)-summand into two reduced variables \(a,b\le Y/\ell\), allowing shared primes. The exact count on each interval in \(d\) uses integer squarefree inclusion–exclusion. A separate low-pair enumeration uses \(\ell=1\) and requires \((a,b)=1\). The two calculations agree after including \(Q\). The trial-factorization reference computes direct high-pair sums at all 159 cutoffs from 2 to 160. For the centered residual, the coefficient times \(\pi^2\) is evaluated as a rational number, and Machin's alternating arctangent series gives a rational enclosure before outward decimal rounding.

## Scout results

| \(X\) | \(Y\) | \(V(X)^2\) | All other inversion cells | \(H_Y(X)\) | Enclosure of \(H_Y(X)+XC(Y)\) |
| ---: | ---: | ---: | ---: | ---: | --- |
| 10,000 | 21 | 676 | −2,446 | −1,770 | [−875.498797, −875.498796] |
| 100,000 | 46 | 3,600 | −31,954 | −28,354 | [−11,563.965659, −11,563.965658] |
| 1,000,000 | 100 | 7,396 | −376,644 | −369,248 | [−144,496.267805, −144,496.267804] |
| 10,000,000 | 215 | 501,264 | −4,335,928 | −3,834,664 | [−1,017,703.941162, −1,017,703.941161] |
| 68,226,537 | 408 | 0 | −29,321,222 | −29,321,222 | [−10,369,696.547706, −10,369,696.547705] |
| 73,791,943 | 419 | 7,502,121 | −31,429,911 | −23,927,790 | [−3,710,896.999777, −3,710,896.999776] |
| 77,774,198 | 426 | 0 | −33,474,874 | −33,474,874 | [−11,818,637.017930, −11,818,637.017929] |

The last three rows are the opening, peak, and closing cutoffs of the 2,739 excursion. At the peak, truncation begins at \(d=88{,}058\), and its total \(T_Y=31{,}429{,}911\) consists of \(+55{,}065{,}547\) from \(\ell=1\) and \(-23{,}635{,}636\) from all \(\ell>1\). The centering leaves about \(2{,}041\) of low-pair error. The residual is negative there because the diagonal \(Q=11{,}215{,}059\) exceeds the singleton square plus that error. The seven signs are finite evidence. The uniform estimate still stalls at the surviving square.

The [Scout receipt](SCOUT_REPLAY.log) records Python 3.12.3, source SHA-256, all assertions, and exit status zero. One nice-priority worker took 7.76 seconds and peaked at 271,340 KiB RSS. Replay with `python3 measure.py 10000 100000 1000000 10000000 68226537 73791943 77774198`.
