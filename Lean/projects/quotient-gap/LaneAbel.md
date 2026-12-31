# What does the reciprocal weight buy?

[Lean](LaneAbel.lean) · [Replay](LaneAbel.log) · [Lane truncation](LaneTail.md) · [Scale assumptions](LaneScale.md)

Fix one of the two residues modulo six and one frequency t. On the half-open interval above a through n, let $P_n$ sum $\mu(d)e^{-it\log d}$ in the residue, and let $L_n$ sum the same terms divided by d. Only the reciprocal is removed. The twist stays.

## The sign of the remainder

At $q_J=6\cdot2^J$, sum the weighted terms separately in each residue class. The unresolved energy is exactly the sum of squared magnitudes of those class totals. Thus the signed sum of the first J splits satisfies $E_J\le |L_b|^2$ at every depth. This is one-sided. The absolute value of the signed sum need not satisfy that comparison.

## Both directions

On $a<n\le b$ write $P_*$ and $L_*$ for the respective maxima of the magnitudes. Abel summation gives

$$
L_b=\frac{P_b}{b+1}+\sum_{n=a+1}^b P_n\left(\frac1n-\frac1{n+1}\right).
$$

The weights are nonnegative and total $1/(a+1)$. Thus $|L_b|\le P_* /(a+1)$, with equality possible for a single prime. This bounds every early signed sum by the square of the same quantity. LaneAbel.localDecay turns a logarithmic estimate for the unweighted twisted prefixes into the local input for LaneScale.product.

Conversely $P_b=bL_b-\sum_{a<n<b}L_n$, so $|P_b|\le(2b-a-1)L_*$. Applying the bounds to every prefix for $b\le2a$ gives

$$
L_*\le P_* /(a+1)\le 3L_*.
$$

For example, on (900,1800] the reverse coefficient is 2699 before division by 901. No logarithmic saving follows just from switching the weights. A bound at a single final endpoint does not control the prefixes.

Each step adds one site. The positive Abel weights telescope and do not spend a separate maximum for each overlapping prefix. There is no disjoint matching of individual factors here. The twisted prefix estimate and the global sum-address bound remain open. No original cancellation estimate, principal window, RH or GRH is assumed.
