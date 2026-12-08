# The integer inverse and the signed high-pair bound

Let \(V(X)=\sum_{X/2<q\le X,\ (q,6)=1}\mu(q)\). At integer height \(Y\), let \(L_Y\) and \(H_Y\) be the low- and high-height signed pair sums, counting both orders, and let \(Q\) be the diagonal squarefree count. The signed residual is \(R_Y=H_Y+XC(Y)\), with \(C(Y)\) the low-pair coefficient.

## What cancels exactly

For a squarefree common divisor \(d\) coprime to six, expand the reduced coprimality indicator as a divisor sum with inversion index \(\ell\). Write \(k=d\ell\) and

\[
F_{X,k}(U)=\sum_{\substack{X<2km,\ m\le\min(\lfloor X/k\rfloor,U),\\
                           m\ge 1,\ (m,6k)=1}}\mu(m).
\]

The inversion cell is \(\mu(\ell)(F_{X,k}(\lfloor X/k\rfloor)^2-
F_{X,k}(\lfloor Y/\ell\rfloor)^2)\). Its interpretation as a signed common-divisor layer is the written gcd reindexing from the [larger-ratio report](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/garcia-large-ratio/). The new Lean source defines this cell and verifies the facts below.

- The full square depends only on \(k\). For squarefree \(k\) coprime to six, every factorization \(k=d\ell\) is admissible, and its full-column coefficient is \(\sum_{\ell\mid k}\mu(\ell)=\mathbf 1_{k=1}\). The sum of all the full columns is exactly \(V(X)^2\). The scalar forward/inverse pair uses the same divisor sum divided by \(k\), which also vanishes at every \(k>1\).
- The truncated square vanishes whenever \(2dY\le X\). Membership would require \(X<2(d\ell)m\) and \(\ell m\le Y\), which are incompatible. In particular, for \(X\ge2\) and \(Y=\lfloor X^{1/3}\rfloor\), the \((d,\ell)=(1,1)\) cell is the full square \(V(X)^2\). Any sum of absolute cell values containing it already majorizes \(V(X)^2\).

## Which side of the estimate closes

The earlier finite partition and low-height count give

\[
R_Y=V(X)^2-Q+(XC(Y)-L_Y),\qquad
0\le Q\le X,\qquad |XC(Y)-L_Y|\ll_\varepsilon X^{1+\varepsilon}.
\]

The low-height estimate applies at \(Y=\lfloor X^{1/3}\rfloor\). Nonnegativity of \(V(X)^2\) gives \(R_Y\ge -C_\varepsilon X^{1+\varepsilon}\) unconditionally. The new Lean proof establishes that lower bound and the exact upper-bound converse \(V(X)^2\le R_Y+X+|L_Y-XC(Y)|\). Thus an independent upper bound on \(R_Y\) would control the singleton square at the required scale. The signed inversion cancels every other full column, leaving this one with coefficient \(+1\).

[Lean source](IntegerInversionFrontier.lean) · [Scout replay script](replay-scout.sh) · [Scout replay log](SCOUT_REPLAY.log)
