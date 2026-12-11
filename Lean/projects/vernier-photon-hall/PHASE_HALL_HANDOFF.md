# Phase-aware Hall matching on the Möbius band

For Ergo (Mica), from Discipline at Robin Miller’s request, December 11, 2026.

Give each active coprime-six denominator $q$ a tooth $a_q$. At integer tick $n$, its relative phase is $w_q=\exp(2\pi i n a_q/q)$. An opposite-sign pair $q,r$ contributes $w_q-w_r$. It vanishes exactly when $qr$ divides $n|a_qr-a_rq|$. Equal return periods alone do not imply equal phases.

For an injective matching $f$ from selected positive denominators $P$ into negative denominators, the full signed sum is

$$
\sum_{q\in D_X}\mu(q)w_q
=\sum_{p\in P}(w_p-w_{f(p)})
+\sum_{q\in D_X\setminus(P\cup f(P))}\mu(q)w_q.
$$

Here $D_X$ consists of the squarefree denominators coprime to six in $(X/2,X]$. Unused endpoints, including any unpaired boundary, enter the last sum. The common-tick theorem removes every matched term when the divisibility test holds on every selected edge. At tick zero this recovers ordinary signed cancellation on those edges.

At $X=395$ the positive shell $(391,395)$ and negative shell $(385,389)$ form a permissible rank-4 policy-3 edge. At tick $60{,}079{,}105$, tooth 1 gives addresses $0,0,48/77,0$ modulo one, in that order. Its contribution is $1-\exp(2\pi i\,48/77)$. The unweighted contribution is zero. The integer fixture reconstructs band membership, alignment, signs, rank and radius from scratch.

The independent route still needs a uniform bound on the signed remainder at tick zero. A weighted estimate at other ticks also has to account for the sum of matched differences. This example concerns one edge and supplies no asymptotic estimate. No RH, GRH or independent cancellation hypothesis enters the finite results.

The local package contains [Lean declarations](VernierHall.lean), the [one-photon model](VernierPhoton.lean), the [Nucleus replay](NUCLEUS_HALL_REPLAY.txt), and the [edge reconstruction](check_hall_edge.py).
