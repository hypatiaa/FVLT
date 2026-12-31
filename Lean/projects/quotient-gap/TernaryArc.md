# Two readings across the ternary and dyadic conductors

[Lean](TernaryArc.lean) · [Nucleus replay](TernaryArc.log) · [Exact cyclic transform](ExactDFT.md) · [Diagnostic](tern93_check.py) · [Data](tern93.csv)

Take $N=4n$, $m=x+1$ on the cyclic array. Retain $\mu(m)$ for $n<m\le N$ separately on classes 1 and 5 modulo 6, giving real signals $f,g$. Write $P$ for raw Fourier energy on $b|e^{2\pi i k/N}-1|\le 2D$, including zero. Put $\omega=e^{2\pi i/3}$.

## What the carrier recovers

At each frequency the three combinations of the transforms $A,B$ are $A+B$, $\omega A+\bar\omega B$, and $\bar\omega A+\omega B$. Their squared magnitudes sum to $3(|A|^2+|B|^2)$. The two rotated energies agree after summing over the symmetric cutoff by conjugate reflection. Thus

$$P(f+g)+2P(\omega f+\bar\omega g)=3(P(f)+P(g)).$$

The left side is Lean's combined cost. The exact modulation uses the physical site $m$ even when $N/3$ is fractional. There is no assumption that frequency windows are disjoint.

## What refinement costs

Let $E_q$ sum the individual powers of the residue restrictions of $f+g$ modulo $q$. Let $R_q$ sum the powers of differences of the two children of each residue modulo $2q$. Each site belongs to one child. The parallelogram law gives $E_q+R_q=2E_{2q}$ and hence

$$E_3+\sum_{j<J}2^jR_{3\cdot2^j}=2^J E_{3\cdot2^J}.$$

Here $E_3$ equals the combined cost divided by three. Odd support makes $E_6=E_3$ since each parent has at most one occupied child. Across depths we telescope, so a repeated site supplies no new independent matching capacity.

## Remaining analytic step

For $D=(\log n)^{16}$ one needs eventually a positive integer $b\le n$ with $4b(\log n)^8\le\sqrt n$ and $D^2 E_3\le C N^2$ for a uniform constant. CarrierPower is equivalent to ArcPower. Under that hypothesis TileMean.avg is $O(n/\log^4 n)$. The identity isolates the needed lower bound on the sum of weighted details relative to the final layer. Positivity alone supplies no such estimate. Neither the hypothesis nor the uniform bound on $W(g)$ is proved. The identities use no original cancellation estimate, principal window, RH or GRH.

## Finite checks

For visibility the NumPy test uses $D=2$ and $b=\lfloor n^{0.45}\rfloor$. The theoretical cutoff includes every bin at these sample sizes with these block lengths. At 900 the rotated power is 182380.4207 by either method. At 10000 it is 7571611.2955 by modulation versus 7570074.0934 by nearest-bin rotation. The split from 6 to 12 raises energy in the first example and lowers it in the second. These are floating-point diagnostics only.
