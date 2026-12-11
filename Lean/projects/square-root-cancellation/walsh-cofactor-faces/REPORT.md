# Walsh cancellation on the actual Möbius cofactor cube

10 December 2026. Contracting selected prime coordinates gives an exact
upper bound for the signed band. On the full cube, contracting a set of
primes has a second arithmetic description: remove those primes from the
coprimality wheel. This identifies precisely what a bound on the individual
face residuals would have to control.

## The signed cofactor table

For a squarefree wheel \(B\) coprime to six, put
\[
V_B(t)=\sum_{t/2<m\le t,\;(m,6B)=1}\mu(m),\qquad V(t)=V_1(t).
\]
Index the cube by subsets \(S\) of the primes of \(B\) and write
\(d_S=\prod_{p\in S}p\). The full table has entries
\(A_X(S)=V_B(X/d_S)\). The interior table keeps those entries with
\(4d_S^2\le X\) and sets the others to zero. The predecessor establishes the
exact signed cofactor identities. In particular, the unnormalized top Walsh
coefficient of the full table is \(V(X)\), and that of the interior table is
the fully interior sum \(J_B(X)\).
[Clipped-band partition and Lean replay](https://github.com/hypatiaa/FVLT/blob/e48a29d1685b2bab83324629d7c16975a069ac57/Lean/projects/square-root-cancellation/squarefree-band-clipping/REPORT.md)

For a subset of the prime coordinates, write \(R\mid B\) for their product
and \(C=B/R\) for the uncontracted wheel. Each face is indexed by \(e\mid C\).
For either table, its signed face total and absolute budget are
\[
F_R(e)=\sum_{r\mid R}\mu(r)A_X(er),\qquad
U_R(X)=\sum_{e\mid C}|F_R(e)|.
\]
Here \(A_X(d)\) denotes the entry indexed by the divisor \(d\). The top
Walsh coefficient is \(\sum_{e\mid C}\mu(e)F_R(e)\), so its absolute value
is at most \(U_R(X)\). Contracting one additional prime replaces two face
totals by their difference. The triangle inequality makes the budget
nonincreasing under inclusion of the selected prime coordinates.

The arithmetic of the full cube gives the stronger identity
\[
F_R^{\rm full}(e)
=\sum_{r\mid R}\mu(r)V_B(X/(er))
=V_C(X/e).
\]
To see this, split each squarefree integer counted by \(V_C(X/e)\) into
\(r=(n,R)\) and \(m=n/r\). The core is coprime to \(6B\), the sign is
\(\mu(r)\mu(m)\), and its window is \(X/(2er)<m\le X/(er)\). This is a
bijection for the nonzero terms with the same window endpoints. The interior
budget differs from the full budget by at most \(2\sqrt X\,\tau(B)\): each
discarded coordinate has \(X/d<2\sqrt X\), and triangle inequality bounds
its contribution to the difference of the budgets.

## What a uniform face estimate would require

For any fixed growth exponent \(A>0\), and any wheel and face schedule
\(1\le R(X)\mid B(X)\le X^A\), a uniform bound
\(U_R^{\rm full}(X)\ll_\varepsilon X^{1/2+\varepsilon}\) for every
\(\varepsilon>0\) is equivalent to the corresponding bound for \(V(X)\).
The lower bound \(|V(X)|\le U_R^{\rm full}(X)\) is the face triangle
inequality. Conversely, write \(\sigma=1/2+\varepsilon/2\). The finite
Euler-factor inverse
\[
V_C(t)=\sum_{h\le t,\;p\mid h\Rightarrow p\mid C}V(t/h)
\]
is the identity in the predecessor's report. A bound
\(|V(t)|\ll_\sigma t^\sigma\) bounds \(U_R^{\rm full}(X)\) by a constant
times
\[
X^\sigma\prod_{p\mid C}\frac{1+p^{-\sigma}}{1-p^{-\sigma}}.
\]
For any \(\delta>0\), the product is \(\ll_{\sigma,\delta} C^\delta\):
above a fixed prime threshold each factor is at most \(p^\delta\), and
the finitely many small factors give a constant. Choose \(\delta\) with
\(A\delta\le\varepsilon/2\). The interior/full error obeys the same
square-root-scale bound by \(\tau(B)=2^{\omega(B)}\ll_\delta B^\delta\).
Thus the equivalence also holds for the interior budget.

The low-degree cancellations of a complete Boolean cube say why the
Walsh readout isolates the signed total. The cofactor entries carry the
actual signed prime-to-wheel sums at different scales, so the size of the
top coefficient remains an independent estimate. The exact cube identity,
budget monotonicity, and arithmetic above require no RH or GRH premise.

## Exact finite controls

The table gives the best absolute face budget over all three-coordinate
choices at each listed cutoff, selected separately for the full and interior
tables. The wheel is the longest initial product of primes from five that
fits below \(X\). The square-root tests compare squared integers to \(X\).

| Cutoff \(X\) | \(V(X)\) | \(J_B(X)\) | Full three-coordinate budget | Interior three-coordinate budget |
| ---: | ---: | ---: | ---: | ---: |
| 10,000 | −26 | 35 | 56 | 39 |
| 100,000 | −60 | −103 | 234 | 201 |
| 1,000,000 | 86 | −328 | 224 | 328 |
| 10,000,000 | 708 | 400 | 1,300 | 906 |
| 68,226,537 | 0 | 3,115 | 5,388 | 6,193 |
| 73,791,943 | −2,739 | 916 | 6,917 | 8,088 |
| 77,774,198 | 0 | 4,192 | 5,462 | 6,682 |
| 100,000,000 | 726 | 6,065 | 5,188 | 6,859 |

The exact replay also records all cofactor entries and the Walsh energy by
degree. Every cutoff in the table fails the unit square-root budget even
for the best two-coordinate policy, for both tables. A three-coordinate
filter can establish useful finite bounds before the final signed
recombination. At the excursion peak, for example, it reduces the full
absolute budget from 127,447 to 6,917.
[Exact landmark data](results.json)

## Fixed primes across the entire excursion

The wheel is \(37{,}182{,}145=5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\)
throughout the inclusive interval \([68{,}226{,}537,77{,}774{,}198]\).
The full face collections have remaining wheels \(96{,}577\) and \(7{,}429\)
for the three- and four-coordinate choices, respectively.
The scan fixes the chosen axes, takes the absolute face budgets at all
9,547,662 integer cutoffs, and checks the signed full and interior totals
against the hashes of the prior independent traces. Each denominator \(n\)
pays its actual Möbius sign on \([n,2n)\), starting at the additional
threshold \(4(n,B)^2\) for the interior table. The three-axis replay also
matches the independently evaluated budgets at the three excursion landmarks.

| Table | Axes | Largest budget / \(\sqrt X\) | Cutoffs exceeding \(\sqrt X\) | Budget at the peak |
| --- | --- | ---: | ---: | ---: |
| Full | 5, 7, 11 | 0.907117 | 0 | 6,917 |
| Full | 5, 7, 11, 13 | 0.534487 | 0 | 4,131 |
| Interior | 5, 7, 11 | 1.028922 | 236,007 | 8,088 |
| Interior | 5, 7, 11, 13 | 0.866304 | 0 | 6,744 |

For the three-axis full case the worst comparison is
\(7909/\sqrt{76{,}018{,}079}\). The corresponding interior budget is
\(8971/\sqrt{76{,}018{,}079}\). The first interior failure is at
\(75{,}470{,}066\). Including the 13-axis then gives a bound on the whole
interior window, with worst comparison \(7553/\sqrt{76{,}014{,}767}\).
The table tests this finite excursion. The required uniform estimate is on
the signed arithmetic face totals at growing cutoffs.
[Exact scan results and trace hashes](excursion.json)

## Lean replay and scope

`CofactorFaceBudget.lean` proves the finite cube statements over arbitrary
integer entries. `alternating_character` proves the exact Walsh pairing
with the parity sign, `alternating_le_faceBudget` proves the face bound,
and `faceBudget_antitone` proves that including additional coordinates
decreases the upper bound. All six printed declarations passed a local
Lean 4.35.0 build with warnings as errors and a `leanchecker` replay.
Their axiom sets contain only `propext` and `Quot.sound`. The arithmetic
identification with the smaller wheel and the uniform equivalence above
are written proofs.
[Lean source](CofactorFaceBudget.lean) · [Replay](LEAN_REPLAY.txt)

## Replay the Lean declarations

Both logs record Neo replays. The [publication replay](PUBLICATION_REPLAY.txt) pins the source
hash and repeats the axiom checks under Lean 4.35.0. This module depends only on Lean.

From this directory, with the Lean toolchain selected with elan:

```powershell
$env:LEAN_PATH = (Get-Location).Path
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true -o CofactorFaceBudget.olean CofactorFaceBudget.lean
leanchecker +leanprover/lean4:v4.35.0 CofactorFaceBudget
```

The finite scan output and landmark data above are separate from the Lean replay.
