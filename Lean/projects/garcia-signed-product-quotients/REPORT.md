# Signed product quotient decomposition

Put \(D=\lfloor\sqrt X\rfloor\), \(f(a)=\mu(a)\mathbf 1_{3\nmid a}\), and \(w(m)=\sum_{a,b\le D,\,ab=m}f(a)f(b)\). For \(q=\lfloor X/m\rfloor\), the centered floor kernel is

\[
\eta_X(m)=\left(q-\lfloor q/3\rfloor\right)-\frac{2X}{3m}
=\frac{q\bmod3}{3}-\frac23\frac{X\bmod m}{m}.
\]

For each quotient bin \(B_q\), define its signed mass \(C_q=\sum_{m\in B_q}w(m)\) and reciprocal moment \(R_q=\sum_{m\in B_q}w(m)/m\). The bin contribution is exactly \((q-\lfloor q/3\rfloor)C_q-(2X/3)R_q\). The Lean grouping statement works for arbitrary finite supports and real weights, so the application takes the set of products above \(D\) and the original signed weights \(w\). It assumes no Möbius estimate.

The Lean replay verifies the nested quotient identity, the remainder formula, the pointwise \(2/3\) bound, the nonpositive kernel sign in \(q\equiv0\pmod3\) and positive kernel sign in \(q\equiv2\pmod3\), and the weighted triangle inequality. The signs here belong to the kernel. The pair coefficient \(w(m)\) is signed too.

**Written large-quotient estimate.** Lean checks the support equivalence \(q\ge Q\iff m\le X/Q\) for positive \(m,Q\). Taking absolute values in these bins costs at most

\[
\frac23\sum_{a\le D}\left\lfloor\frac{X}{Qa}\right\rfloor
\le \frac{2X}{3Q}(1+\log D),
\]

for \(D\ge1\). For \(Q\ge cD\) this leaves an \(O_c(\sqrt X\log X)\) contribution. The harmonic pair-count inference is a written proof here. The verified Lean lemma supplies its support and kernel bound. The required signed estimate on the remaining quotients together with the main term is open.

[Lean source](SignedProductQuotients.lean) · [Scout replay](SCOUT_REPLAY.log) · [Replay script](replay-scout.sh)
