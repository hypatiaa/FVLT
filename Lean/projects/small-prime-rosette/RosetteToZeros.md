# From the FVLT rosette to the zeta spiral

[Rosette code](https://github.com/hypatiaa/FVLT/blob/df466b7a1554779a7147401945869e5ced151c0e/guide.html#L638-L657) · [Sum](https://github.com/hypatiaa/FVLT/blob/df466b7a1554779a7147401945869e5ced151c0e/guide.html#L711-L719) · [Zeta arrows](https://github.com/hypatiaa/FVLT/blob/df466b7a1554779a7147401945869e5ced151c0e/viewers_latest/zeta_phasor_viewer_v0_6.html#L132-L135) · [Tail, twins and spiral](https://github.com/hypatiaa/FVLT/blob/df466b7a1554779a7147401945869e5ced151c0e/viewers_latest/zeta_phasor_viewer_v0_6.html#L228-L285)

## One prime address, two readings

Write $n=\prod p^{v_p(n)}$. The FVLT pen $P(s,x)=\exp(\pi i s x)$ combines prime contributions by multiplication. For $6=2\cdot3$ the rosette at cutoff 12 gives $P(k,2(1/8+1/9))$. Its coefficient is $M(2)=0$. The spiral gives $6^{-\sigma}P(t,-(\log 2+\log 3)/\pi)$. This arrow is visible. Both the frequencies and the weights change.

## What the guide computes

For integer $X\ge1$ put $S_X=\{p:p^2\le X\}$, $q_p=p^{\lfloor\log_p X\rfloor}$ and $Q=\prod_{p\in S_X}q_p$. The fair-clock sum in mathematical coordinates (reverse the SVG y sign) is

$$R_X(k)=\sum_{d\le X,\ p\mid d\Rightarrow p\in S_X} M(\lfloor X/d\rfloor)P\left(k,2\sum_{p\in S_X}v_p(d)/q_p\right).$$

The physical picker display and the fair-clock sum have separate code. The sum uses whole ticks for its average. If the frequency in turns is integral, multiply by $Q$ and reduce modulo each $q_p$. Coprimality forces $q_p\mid v_p(d)$. Since $0\le v_p(d)<q_p$, only $d=1$ survives. Thus

$$C_X=Q^{-1}\sum_{k=1}^{Q}R_X(k)=M(X).$$

The code supplies M by sieve. A full turn recovers its fixed term exactly and gives no bound on its size.

## From balances to zeros

Set $C_0=0$. Then $a_n=C_n-C_{n-1}=\mu(n)$. Dirichlet inversion gives $b_1=1$ and

$$b_n=-\sum_{d\mid n,\ d>1} a_d b_{n/d}=1\quad(n>1).$$

Indeed the sum of the Möbius values over all divisors of $n>1$ is $\prod_{p\mid n}(1-1)=0$, proving the recursion by induction. The viewer uses unit coefficients directly. This derivation recovers them from the entire sequence of balances.

For $z=\sigma+it$ the individual arrow is $A_n=b_n n^{-\sigma}P(t,-\log n/\pi)$. In the open critical strip an exact zero test is

$$\zeta(z)=0\iff \sum_{j\ge1}(A_{2j-1}-A_{2j})=0.$$

The differences are $O_z(j^{-1-\sigma})$ by integration of the derivative. For $\sigma>1$ subtract twice the even terms from the full series. Analytic continuation gives $(1-2^{1-z})\zeta(z)$ for the paired sum, with nonzero prefactor inside the strip. [DLMF §25.2](https://dlmf.nist.gov/25.2#E3)

The right panel uses another computation. It adds the Euler–Maclaurin tail through $B_{16}$ to $\sum_{n<N}A_n$. The exact expression also needs the truncation remainder. The left panel uses $A+\chi(z)B+R$ with $B=\sum_{n\le\lfloor\sqrt{t/(2\pi)}\rfloor} n^{z-1}$ and A the corresponding direct sum. The implementation obtains R by subtracting the two contributions from its numerical zeta evaluation. The twins therefore cannot independently certify a zero.

## Numerical replay

Run node replay600.cjs PATH_TO_PINNED_PAGES with the linked checkout and moves100.json (FVLT MertensPen N=100). The script executes the original formula blocks, extends the sieve to all cutoffs through 600, checks the first 100 against the instrument, and compares every blue vertex. It uses the fixed coefficient directly for large cutoffs. At X=12 the ten-tick mean is −2.203950 − 0.256761i and the 72-tick mean is −2 to rounding.

| t at σ=½ | Blue sum through 599 | Orange correction | Final magnitude |
|---|---|---|---|
| 14.134725141734695 | 1.066572 − 1.363619i | −1.066572 + 1.363619i | 1.38 × 10⁻¹⁴ |
| 22.752 | 2.279860 + 0.928195i | −0.923904 − 0.551445i | 1.407322 |
| 32.479 | 0.739384 + 0.377510i | −0.299861 − 0.691662i | 0.540251 |

The first height was supplied. This tests the construction, not zero discovery.

## What remains

For $\Re z>1$, $1/\zeta(z)=z\int_1^\infty C_{\lfloor x\rfloor}x^{-z-1}dx$ by summation by parts. An independent estimate $C_X=O_\epsilon(X^{1/2+\epsilon})$ for every positive ε would extend that integral holomorphically throughout $\Re z>1/2$, ruling out zeros there. The functional equation would reflect this exclusion. No such estimate is derived here. See [the proof map](RingProof.md) for the exact Lean statements. The animation replay uses floating point.
