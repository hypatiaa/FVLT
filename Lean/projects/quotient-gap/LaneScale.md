# How large must the cutoff be?

[Lean](LaneScale.lean) · [Replay](LaneScale.log) · [Local estimate sought](PartnerSource.md) · [Moving interval](Moving.md)

The source in Moving.product tests every subinterval, including singleton primes. If $U<p\le N$ is prime with residue 1 or 5 modulo six, its own lane on $(p-1,p]$ has magnitude $1/p$ at every frequency. Thus $V\ge1/p$. The required saving $2F^2R^{10}V\le1$ forces $p\ge2F^2R^{10}$. At $U=30$, $N\ge31$, $R\ge2$, $F\ge1$ this fails already at 31. This obstructs that particular sufficient condition even when the final product might be small. It says nothing against cancellation between different sites.

For a growing cutoff $U>1$, suppose every allowed lane starting at $a\ge U$ obeys
$$
|\mathrm{lane}_r(t;a,b)|(\log a)^{10k+3}\le C,\quad |t|\le a^A.
$$
If $XR^{30}/H\le U^A$, the same $V=C/(\log U)^{10k+3}$ works throughout the required frequency band. Take $R\le D(\log U)^k$ and $F\le D\log U$. The saving costs at most $2CD^{12}/\log U$, at most one when $\log U\ge2CD^{12}$. This is a sufficient threshold, with no optimality claim.

LaneScale.product applies these estimates with the other block and scale assumptions unchanged. The local decay hypothesis remains external. The proof selects an interval at a time, adds no new endpoint charges, and inherits the normalized incidence accounting. It does not give a global matching of individual factors. Neither the original bound, principal window, RH nor GRH is assumed. Uniform signed cancellation remains open.
