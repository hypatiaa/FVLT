# The integer inverse and the signed high-pair bound

Let \(V(n)=\sum_{n/2<q\le n,\,(q,6)=1}\mu(q)\) for integer \(n\ge 1\), and put \(V(0)=0\). The reciprocal band uses the addresses \(1/q\in[1/n,2/n)\). Its inverse recovers \(q\) and the original coefficient \(\mu(q)\). [Checked reciprocal band](https://github.com/hypatiaa/FVLT/blob/bca7a1ea365175863b5e3491ea448642708c45dd/Lean/projects/garcia-principal-join/ReciprocalGarciaBand.lean#L12)

## Sum the powers of three before inverting

Use the finite weighted average
\[
A(n)=\sum_{k\le n,\,(k,6)=1}\frac{V(\lfloor n/k\rfloor)}{k}.
\]
The checked relation \(M(x)=V(x)-V(x/3)\) gives \(V(n)=\sum_{j\ge0} M(\lfloor n/3^j\rfloor)\). The tail beyond \(3^j>n\) is zero. With \(S_6(n)=\sum_{(k,6)=1,\,k\le n}M(\lfloor n/k\rfloor)/k\), finite rearrangement gives \(A(n)=\sum_{j\ge0}S_6(\lfloor n/3^j\rfloor)\). [Mertens and band identity in Lean](https://github.com/hypatiaa/FVLT/blob/8370e7a4e1fb87caf50404b767b7d9af6c3eec19/Lean/projects/farey-character-bridge/CrystalBridge.lean#L283-L292) · [Checked inverse for the scalar](https://github.com/hypatiaa/FVLT/blob/bca7a1ea365175863b5e3491ea448642708c45dd/Lean/projects/garcia-principal-join/ported/StatementPins.lean#L97-L103)

Inverting the average gives the exact integer identity
\[
V(n)=\sum_{k\le n,\,(k,6)=1}\frac{\mu(k)}{k}\, A(\lfloor n/k\rfloor).
\]
Expand \(A\) and group by the product \(m=k\ell\). Nested integer division gives \(\lfloor\lfloor n/k\rfloor/\ell\rfloor=\lfloor n/m\rfloor\). The coefficient on \(V(\lfloor n/m\rfloor)\) is \(m^{-1}\sum_{k\mid m}\mu(k)\), zero for \(m>1\) and one for \(m=1\). This derivation uses only the divisor Möbius identity.

## The small arguments are within a square-root budget

Let \(K=\lfloor\sqrt n\rfloor\) and retain
\[
U(n)=\sum_{k\le K,\,(k,6)=1}\frac{\mu(k)}{k}\,A(\lfloor n/k\rfloor).
\]
For \(t\ge1\), the elementary bound \(|V(t)|\le t\) gives \(|A(t)|\le\zeta(2)t\). For every positive integer \(n\),
\[
|V(n)-U(n)|\le \zeta(2)n\sum_{k>K}k^{-2}\le\frac{\zeta(2)n}{K}\le 2\zeta(2)\sqrt n.
\]
Summing the powers of three into \(A\) before cutting off the inverse avoids a logarithm in this tail estimate. Uniform square-root cancellation with an arbitrary exponent loss is therefore equivalent to bounding the signed sum \(U(n)\) at that rate. In \(U(n)\) the \(k=1\) term is \(A(n)\), and the remaining nonzero terms have integer arguments at most \(n/5\).

The forward average also bounds how much earlier scales can hide a large band record. For \(a\ge1/2\) define \(B_a(T)=\max_{1\le n\le T}|V(n)|/n^a\). Then
\[
\frac{|A(n)-V(n)|}{n^a}\le r B_a(T),\quad
r=\sum_{k>1,\,(k,6)=1}k^{-3/2}<\frac{16}{35},\qquad 1\le n\le T.
\]
The last inequality follows by summing over \(6j\pm1\), \(j\ge1\). Each decreasing series is at most its first term plus its integral from 1 onward, so \(r\le5^{-3/2}+7^{-3/2}+1/(3\sqrt5)+1/(3\sqrt7)<16/35\). Consequently at any normalized record \(n\), \(|A(n)|\ge(19/35)|V(n)|\). Equivalently, a uniform bound for \(A\) would transfer to \(V\) with a constant factor. The average cannot suppress a normalized band record by more than this factor using smaller cutoffs alone.

## Where the high pairs stall

For \(Y=\lfloor n^{1/3}\rfloor\) let \(H_Y\) be the signed high-pair sum with both orders counted, \(L_Y\) the low-pair sum, \(Q\) the diagonal, and \(C(Y)\) the low-pair density coefficient. The checked pair partition gives
\[
H_Y(n)+n C(Y)= V(n)^2-Q(n)+n C(Y)-L_Y(n).
\]
The known diagonal and low-pair error bounds give the lower bound \(H_Y(n)+n C(Y)\ge -C_\varepsilon n^{1+\varepsilon}\), since \(V(n)^2\ge0\). A one-sided upper bound of order \(n^{1+\varepsilon}\) on the same residual, for every \(\varepsilon>0\), is equivalent to square-root cancellation for \(V\). [Exact checked partition and transfer](https://github.com/hypatiaa/FVLT/blob/d3f7686dbfa05501da2c56ca9001f87791157077/Lean/projects/garcia-pair-count/GarciaBalance.lean#L153-L172)

In the integer gcd inversion for \(H_Y\), group the untruncated squares by \(k=d\ell\). For each squarefree \(k\) coprime to six, the coefficient is \(\sum_{\ell\mid k}\mu(\ell)\). Thus all untruncated cells with \(k>1\) cancel exactly after grouping. At \(k=1\), the coefficient is one and the surviving square is \(V(n)^2\). A truncated cell can be nonzero only when \(d>n/(2Y)\), and the sum of all truncated cells is \(Q+L_Y\). [Signed gcd-layer expansion](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/garcia-large-ratio/)

The missing estimate can now be written explicitly on the integers:
\[
\left|\sum_{k\le\lfloor\sqrt n\rfloor,\,(k,6)=1}
   \frac{\mu(k)}{k} A(\lfloor n/k\rfloor)\right|
\le C_\varepsilon n^{1/2+\varepsilon}.
\]
The unconditional tail bound leaves this whole signed large-argument sum. In particular its coefficient-one endpoint survives. The quantitative estimates in this note are written proofs. They use neither the principal automorphic window nor RH or GRH.
