# An unconditional benchmark for the tick-zero remainder

This written derivation starts from the replayed identity $R(X)=V(X)$ for the signed reverse-greedy remainder. It identifies a genuine sublinear bound and locates the missing power saving. The analytic input below is a published theorem. This transfer has not been replayed in Lean. [Formal identity](ReverseGreedyZero.lean#L137)

Write $M(x)=\sum_{n\le x}\mu(n)$ and $M_6(x)=\sum_{n\le x,(n,6)=1}\mu(n)$. Put either sum equal to zero for $0\le x<1$. One unconditional estimate of Lee and Leong gives $|M(y)|\le A y\exp(-a\sqrt{\log y})$ for all $y\ge 2$ after adjusting the constants. [Lee and Leong, *New explicit bounds for Mertens function and the reciprocal of the Riemann zeta-function*](https://arxiv.org/abs/2208.06141)

In version 5 their classical-region bound has a prefactor $y\log y$. Since $\log\log y=o(\sqrt{\log y})$, reducing the exponential constant absorbs that logarithm.

Removing the two Euler factors gives

$$M_6(x)=\sum_{d=2^i3^j\le x} M(x/d),\qquad i,j\ge 0.$$

At a given integer $n$, its coefficient on the right is the sum of $\mu(n/d)$ over such divisors. On each of the prime axes 2 and 3 the local sum is one if the exponent of the prime in $n$ is zero and zero otherwise. Every other prime retains its Möbius coefficient.

For $x\ge4$ split at $d=\sqrt x$. Below the split, $\log(x/d)\ge\tfrac12\log x$ and $\sum_{i,j\ge0}2^{-i}3^{-j}=3$. This part is at most $3Ax\exp(-a\sqrt{\log x/2})$ in absolute value. Above the split use $|M(x/d)|\le x/d$ and $d^{-1}\le x^{-1/4}d^{-1/2}$. This part is at most

$$\frac{x^{3/4}}{(1-2^{-1/2})(1-3^{-1/2})}.$$

Since $R(X)=M_6(X)-M_6(X/2)$, there are constants $c,C>0$ such that, for every integer $X\ge2$,

$$|R(X)|\le CX\exp(-c\sqrt{\log X}).$$

This is sublinear. For each fixed $0<\varepsilon<1/2$, the ratio of this envelope to $X^{1/2+\varepsilon}$ diverges. The exponent of that ratio is $(1/2-\varepsilon)\log X-c\sqrt{\log X}$.

## A check against circularity

A square-root-with-loss bound for $R$ would also bound the ordinary Mertens function at the same exponent. First telescope $V(x/2^j)$ to recover $M_6(x)$, using floors for real arguments. For $\theta=1/2+\varepsilon>0$ the geometric sum costs at most $(1-2^{-\theta})^{-1}$. Then invert the two prime-axis sums:

$$M(x)=M_6(x)-M_6(x/2)-M_6(x/3)+M_6(x/6).$$

Using a square-root bound for $M$ as input would therefore reintroduce a conclusion of the desired proof. The unconditional benchmark above avoids that assumption. Proving the missing small-loss estimate by the matching route still requires a signed arithmetic estimate on unused endpoints or a sufficiently strong bound on both unused populations.
