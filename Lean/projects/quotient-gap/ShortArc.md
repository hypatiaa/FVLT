# What forces the weighted difference estimate?

[Lean](ShortArc.lean) · [Replay](ShortArc.log) · [Conductor identity](TernaryArc.md) · [Numerical check](short94_check.py) · [Table](short94.csv)

**Answer.** The refinement identities alone do not force ArcPower. For the Möbius masks a short-interval theorem supplies the missing arithmetic estimate on paper. Lean checks the transfer from ShortMoment and the finite exceptional-set calculation. The outside theorem and its specialization below remain external to the kernel.

## Why positive detail energies alone fall short

Use the previous notation with $N=4n$, $D=(\log n)^{16}$. Write $S_J=\sum_{j<J}2^j R_{3\cdot 2^j}$. The difference $2^J E_{3\cdot 2^J}-S_J$ is exactly $E_3$ at every depth. Even the first forced difference $R_3=E_3$ does not reduce it.

Replace $\mu$ by $|\mu|$ without changing a single occupied site. Among the $3n$ integers in $(n,4n]$, at least $n-O(1)$ are coprime to six. Removing multiples of squares of primes at least five costs at most $3n\sum_{k\ge5}k^{-2}+O(\sqrt n)\le 3n/4+O(\sqrt n)$ by the integral test. One channel therefore has at least $n/8-O(\sqrt n)$ positive sites. Its zero frequency alone precludes ArcPower for every choice of width. This control preserves all partition identities and refutes a deduction from them alone. It does not refute cancellation for the signed population.

## External arithmetic argument for the actual signs

Use Matomäki, Radziwiłł, Shao, Tao and Teräväinen, *Higher uniformity of arithmetic functions in short intervals II. Almost all intervals*, [equation (1.4)](https://arxiv.org/pdf/2411.05770v2#page=3) and [Theorem 3.1(i)](https://arxiv.org/pdf/2411.05770v2#page=26). Choose $T=0$, $A=40$, $\theta=1/3$, and a sufficiently small fixed $\varepsilon<1/15$. This is a stronger specialization in logarithmic saving and a shorter length than the earlier TileMean.MajorArc interface.

Set $h=\lfloor n^{2/5}\rfloor$ and $b=\lfloor n^{9/20}\rfloor$. Eventually $4hD\le b$ and $4b\log^8 n\le\sqrt n$, by power domination of fixed log powers. Apply the theorem at $X=n/2,n,2n$ with $H=h$. Each satisfies $X^{1/3+\varepsilon}\le h\le X$ eventually.

For a start $0\le t<N$, the cyclic sum reads $m=t+1,\dots,t+h$ restricted to $(n,4n]$ and residue 1 or 5 modulo six. Wrapped terms vanish because $h\le n$. Nonempty windows have $t\ge n/2$ eventually. For all real $x\in[t,t+1)$ the integers in $(x,x+h]$ are exactly those in $(t,t+h]$. The clipped residue slice is an arithmetic progression inside this interval, covered by the starred supremum. At a good real start its magnitude is at most $h/\log^{40}X\le h/D$ eventually. Thus any failing integer start contributes a whole unit cell to the union of the three exceptional sets. The cells are disjoint, giving $O(N/\log^{40}n)$ failures even for the union of both classes.

Good starts cost at most $h^2/D^2$ each and bad starts at most $h^2$. Therefore for each real channel $f$,

$$D^2\sum_t |B_h f(t)|^2\le C N h^2.$$

This is ShortMoment. No RH, GRH, principal window estimate or original cancellation bound enters.

## Kernel-checked transfer

For every retained frequency $z=e^{2\pi i k/N}$ the box multiplier differs from $h$ by at most $h^2|z-1|\le h/2$. Parseval gives $h^2 P(f)\le4N\sum_t|B_h f(t)|^2$. This proves ArcPower from ShortMoment and the conditional crossing average $O(n/\log^4 n)$. Combining the two channels, ShortArc.balance proves simultaneously for all depths

$$D^2\,2^J E_{3\cdot 2^J}\le D^2 S_J+8 C N^2.$$

The residue split charges a site to one child. The sliding windows overlap, but normalized by $1/h$ each site's total coefficient across the cyclic starts is one. Parseval measures that single averaged operator. No disjoint matching of the windows is claimed. The all-depth bound uses one remainder budget independent of depth. The uniform pointwise bound for $W(g)$ remains open.

## Diagnostic

With $D=2,b=256,h=32$ the cyclic sums agree exactly with zero-padded windows. At $n=10000$ the normalized remainder $E_3/N^2$ is 0.00118798 for signed weights and 0.03457844 for the support control. These illustrative widths do not test the asymptotic logarithmic parameters.
