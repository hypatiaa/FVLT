# A uniform cutoff for lane interference

[Lean](LaneTail.lean) · [Replay](LaneTail.log) · [First separation](LaneFold.md) · [Moving window](Moving.md)

Let $q_J=6\cdot 2^J$ and let $E_J$ sum the signed contributions of the first J splits of one twisted Möbius lane. For integers $a<b\le 2a$ put $m=b-a$. At every real frequency,

$$
\left|\left|\mathrm{lane}_r(t;a,b)\right|^2-E_J\right|
\le \frac{m(1+\lfloor(m-1)/q_J\rfloor)}{(a+1)^2}
\le \frac1{q_J}+\frac1{a+1}.
$$

The residual contains the diagonal and all still-congruent ordered pairs. For a fixed first site, map each partner e to the quotient of e minus the first possible site by the modulus. Equal quotient and equal residue imply identical partners. Each term costs at most the reciprocal square of the first possible site. This counts the unresolved energy once at the chosen depth. A site can participate in several pairs. The count supplies no disjoint matching of original factors.

On (900,1800] at J = 7 the modulus is 768. There are at most two partners per row, including the diagonal. The error is at most 1800/811801 for every frequency.

## What remains

For a positive target V choose the depth and lower cutoff U so that both $q_J$ and $U+1$ are at least $4/V^2$. Then the one-sided bound $E_J\le V^2/2$ on each required interval and lane implies PartnerBand.Source. The required number of splits depends only on V for a fixed tolerance. The early sum still needs a proof at the required scale. This result concerns conjugate lane energy. It does not bound the sum-address mask for W or assume the original estimate, principal window, RH or GRH.
