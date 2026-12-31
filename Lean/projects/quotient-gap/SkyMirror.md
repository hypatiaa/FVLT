# Mirrored flow at the cusp

[Lean](SkyMirror.lean) · [Replay](SkyMirror.log) · [Enumeration](mirror117.py) · [Earlier two-frequency probe](SkyLift.md)

At a fixed height the two sky coordinates $u+iy$ and $-u+iy$ have conjugate multipliers. Their orbits from zero are conjugate by induction on $z\mapsto z^2+c$. The cusp map commutes with conjugation, reversing the imaginary part. The real two-frequency readout is identical on the two sides. Negating a multiplier instead makes a half-turn. The two operations agree on a purely imaginary multiplier.

## A product phase

Use a different address from the logarithmic test in SkyLift. For a product p in the original band of sites put $x=p/(2n^2)$. Thus $1/2<x\le3/2$. Reflection about 1 sends p to $q=4n^2-p$ if available. The centered turns are exact negatives. The active strip $3/4<x<1$ reflects to $1<x'<5/4$. The potential endpoint at x = 1 would require an even product and is excluded. The strip weights are two and one. Even opposite signs leave a residual of one signed unit per paired ordered contribution.

If $ab+cd=4n^2$ and $a,b$ are squarefree in $(n,2n)$, neither a nor b can equal c or d. A shared a would divide $(2n)^2$, hence divide $2n$, impossible between n and $2n$. No oddness is needed here. The result permits diagonal pairs and does not make the collection of matches disjoint.

## Exact finite enumeration

Use all squarefree sites coprime to six in $(n,\sqrt3 n]$. Count active products once. For sign counts take all combinations of factorizations of each reflected product pair, with factors sorted on each side.

| n | Active products | Mirror present | Same sign combinations | Opposite sign combinations |
|---:|---:|---:|---:|---:|
| 899 | 8937 | 167 | 87 | 82 |
| 900 | 8956 | 357 | 180 | 188 |
| 901 | 8959 | 169 | 83 | 90 |

At n = 900, both $905\cdot1355+1295\cdot1555$ and $905\cdot1523+1237\cdot1505$ equal $4n^2$. Both use 905. Lean checks these equalities and the strict strip inequalities. The script checks the populations and signs separately.

An absent reflected factorization, a different kernel weight and a shared site across matches are distinct obstructions. No global matching or uniform cancellation follows from this symmetry alone. No original estimate, principal window, RH or GRH is assumed.
