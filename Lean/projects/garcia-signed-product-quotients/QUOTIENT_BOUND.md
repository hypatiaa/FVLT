# A partial bound for the signed quotient-product sum

Let \(X\) be a positive integer, \(D=\lfloor\sqrt X\rfloor\), and \(f(a)=\mu(a)\mathbf 1_{3\nmid a}\). The partial sums of \(f\) equal \(V\). The earlier small-factor identity is \(V(X)=2V(D)-P(X)-E_{\le D}(X)-E_{>D}(X)\), where
\[
P(X)=\frac{2X}{3}\left(\sum_{a\le D}\frac{f(a)}a\right)^2,
\qquad
E_{>D}(X)=\sum_{a,b\le D,\,ab>D}f(a)f(b)\left(\left\{\frac X{3ab}\right\}-\left\{\frac X{ab}\right\}\right).
\]
The error \(E_{\le D}\) uses the same kernel on products \(ab\le D\). Its absolute size is \(O(D\log(2D))\) by counting pairs and bounding the kernel by \(2/3\). [Earlier written convolution reduction](SMALL_FACTOR.md)

## Exact grouping and centering

Write \(m=ab>D\), \(q=\lfloor X/m\rfloor\), and \(c_D(m)=\sum_{a,b\le D,\,ab=m}f(a)f(b)\). For \(I_q=(X/(q+1),X/q]\cap(D,D^2]\), set \(C_q=\sum_{m\in I_q} c_D(m)\) and \(R_q=\sum_{m\in I_q}c_D(m)/m\). Then
\[
E_q=\big(q-\lfloor q/3\rfloor\big)C_q-\frac{2X}{3}R_q,
\qquad E_{>D}=\sum_q E_q.
\]
The equality uses \(\lfloor X/(3m)\rfloor=\lfloor q/3\rfloor\). Within a quotient group the kernel is
\[
\frac{(q\bmod 3)-1}{3}-\frac23\left(\{X/m\}-\frac12\right).
\]
The residue part across complete groups is \(\tfrac13\sum_j(C_{3j+2}-C_{3j})\), with empty groups given zero weight. The fractional part gives a separate signed variation within each group. Combining the main term with all quotient groups cancels the reciprocal-weighted large products exactly, leaving
\[
P(X)+E_{>D}(X)=\frac{2X}{3}\sum_{m\le D}\frac{c_D(m)}m+\sum_q\big(q-\lfloor q/3\rfloor\big)C_q.
\]

Every nonzero factorization of a fixed \(m\) contributes the same sign \((-1)^{\Omega(m)}\), where \(\Omega\) counts prime factors with multiplicity. Cancellation must therefore compare distinct products. If \(m\) is a square, squarefreeness of both factors forces \(a=b\), so these products contribute at most \(2D/3\) to the absolute centered correction. For \(q\equiv0\pmod3\) the kernel is nonpositive, and for \(q\equiv2\pmod3\) it is positive. Both classes can still have signed coefficients of either sign.

## Quotients that are already within budget

For any integer \(Q\ge1\), put \(T=\min(D^2,\lfloor X/Q\rfloor)\). The groups \(q\ge Q\) contain only \(D<ab\le T\). The kernel has absolute value at most \(2/3\), and at least one factor in each such pair is at most \(\sqrt T\). Thus if \(T>D\),
\[
\sum_{q\ge Q}|E_q|
\le \frac43\sum_{a\le\sqrt T}
 \big(\lfloor T/a\rfloor-\lfloor D/a\rfloor\big)
\le\frac43\big((T-D)(1+\log\sqrt T)+\sqrt T\big).
\]
If \(T\le D\) the tail is empty. In particular \(Q=\lceil D/2\rceil\) gives \(O(D\log(2D))\) uniformly. The same argument allows \(Q\) as small as \(D\) divided by any fixed power of \(1+\log D\), within a logarithmic loss.

## A bound that uses the signed smaller prefixes

Let \(B(D)=\max_{1\le t\le D}|V(t)|/\sqrt t\). In a group \(q\ge1\), put \(T_q=\min(D^2,\lfloor X/q\rfloor)\). Split its pairs into the region \(a\le\sqrt{T_q}\), the transposed region \(b\le\sqrt{T_q}\), and their overlap with negative multiplicity. In each region, fixing \(a\) gives an integer interval of \(b\)'s. The kernel is monotone in \(b\) inside the group, bounded by \(2/3\), and has variation at most \(2/3\). Abel summation on a row with upper endpoint \(u\) bounds its signed sum by \(2 B(D)\sqrt u\le 2 B(D)\sqrt{T_q/a}\). Summing the rows yields
\[
|E_q|\ll B(D)(X/q)^{3/4}.
\]
Summing this for \(q\le Q\) and counting pairs for \(q>Q\) gives
\[
\sum_q |E_q|\ll B(D)X^{3/4}Q^{1/4}+\frac XQ\log(2X).
\]
For \(X\ge 2\), write \(L=\log(2X)\) and take \(Q=\lceil X^{1/5}(L/B(D))^{4/5}\rceil\). The quantity inside the ceiling is at least one because \(1\le B(D)\le X^{1/4}\). This proves \(O(X^{4/5}B(D)^{4/5}L^{1/5})\) for the absolute grouped correction, independently of the main term. It uses cancellation of the actual Möbius signs along each row. Taking absolute values across rows and quotient groups is the step that still loses a power even when \(B(D)\) is bounded.

## The main term from the smaller normalized maximum

The unconditional bound on the main term is \(P(X)\ll D B(D)^2\). For a direct proof, set \(\psi(u)=u^2(1-u)^3\) on \([0,1]\) and zero elsewhere, \(\theta(u)=-u\psi'(u)\), and \(e(k)=\mathbf1_{3\nmid k}\). Both functions and their first derivatives extend continuously by zero, with integrable second derivatives. Composite trapezoid quadrature on the grids of spacing \(1/y\) and \(3/y\) gives, for either function \(\phi\),
\[
\sum_{k\ge1}e(k)\phi(k/y)=\frac{2y}{3}\int_0^1\phi(u)\,du+O_\phi(y^{-1}).
\]
Here the endpoint term at zero vanishes. The bound follows by summing the local trapezoid errors, each bounded by a constant times the square of the grid spacing times the integral of \(|\phi''|\) on that interval. Now put \(W(y)=\sum_{k\ge1}e(k)\psi(k/y)=cy+r(y)\) with \(c=\tfrac23\int_0^1\psi=1/90\). Each sum is locally finite in \(y>0\), and \(W'(y)=y^{-1}\sum_{k\ge1}e(k)\theta(k/y)\). Integration by parts gives \(\int\theta=\int\psi\). Hence \(r(y)=O(y^{-1})\) and \(r'(y)=O(y^{-2})\).

The exact identity \(f*e=\delta_1\) gives
\[
\psi(1/D)=cD\sum_{a\le D}\frac{f(a)}a+\sum_{a\le D}f(a)r(D/a).
\]
For \(1\le t\le D\), the weight \(r(D/t)\) has derivative \(O(1/D)\). Abel summation with \(|V(t)|\le B(D)\sqrt t\) now bounds the last sum by \(O(B(D)\sqrt D)\). Consequently \(\left|\sum_{a\le D}f(a)/a\right|\ll B(D)/\sqrt D\), proving the main-term bound. In particular the joint bound obtained so far is
\[
|P(X)+E_{>D}(X)|\ll D B(D)^2+X^{4/5}B(D)^{4/5}(\log(2X))^{1/5}.
\]
The quadratic dependence on \(B(D)\) in the main term and the exponent \(4/5\) in the correction are both larger than the linear square-root budget that would give the recurrence below.

## The remaining signed estimate

Take \(Q=\lceil D/2\rceil\). The unresolved term is \(J(X)=P(X)+\sum_{q<Q}E_q\), with the other terms already within \(O(D\log(2D))\). The reciprocal terms for products \(m>\lfloor X/Q\rfloor\) cancel exactly against the main term. Equivalently,
\[
J(X)=\frac{2X}{3}\sum_{m\le\lfloor X/Q\rfloor}\frac{c_D(m)}m+\sum_{q<Q}\big(q-\lfloor q/3\rfloor\big)C_q.
\]
A useful sufficient statement at records of \(|V(X)|/\sqrt X\) is
\[
|J(X)|\le C D(1+B(D)).
\]
It need only be linear in the normalized maximum from the smaller scale. The exact identity and the two elementary tails would then give \(B(X)\le C_1\log(2X)+C_2 B(\lfloor\sqrt X\rfloor)\). A maximizing record at some \(n\le X\) gives the same inequality at an arbitrary \(X\) by monotonicity. Iterating the square-root step yields \(B(X)=O((1+\log X)^p)\) for any fixed \(p>\max(1,\log_2 C_2)\), after enlarging the constant over a finite initial interval. This would reach the square-root bound with every positive exponent loss. The linear joint estimate remains open. These are written arguments using neither RH nor GRH.

Bounding \(P(X)\) separately at the desired rate would itself give square-root cancellation. On the subsequence \(X=D^2\), write \(S(D)=\sum_{a\le D}f(a)/a\). An estimate \(P(D^2)\ll_\varepsilon D^{1+2\varepsilon}\) would give \(S(D)\ll_\varepsilon D^{-1/2+\varepsilon}\). The exact Abel identity \(V(D)=D S(D)-\sum_{t<D}S(t)\) would then give \(V(D)\ll_\varepsilon D^{1/2+\varepsilon}\). This is why the lower quotients and the main term belong in the same estimate.

[Scout numerical evidence](scout-numeric/REPORT.md) · [Lean quotient grouping](SignedProductQuotients.lean#L94) · [Scout kernel replay](SCOUT_REPLAY.log)
