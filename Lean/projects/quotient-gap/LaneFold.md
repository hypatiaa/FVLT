# Where does the interference enter a Möbius lane?

[Lean](LaneFold.lean) · [Replay](LaneFold.log) · [Cutoff obstruction](LaneScale.md) · [The different signed clock](SuccessiveClock.md)

Use the actual terms $z_d=\mu(d)1_{d\bmod 6=r}e^{-it\log d}/d$ on $(a,b]$. At $q_j=6\cdot 2^j$ retain ordered pairs congruent modulo $q_j$. Write $C_j$ for the sum of $\Re(z_d\overline{z_e})$ over pairs still together there but separated modulo $2q_j$. For $q_J>b$,

$$
\left|\sum z_d\right|^2=\sum |z_d|^2+\sum_{j<J} C_j.
$$

Nesting gives a unique split for each distinct pair in the original lane. The two orientations together contribute twice the real part. Different pairs can share a site. This is exact accounting for ordered pairs within one interval and supplies no disjoint endpoint matching across pairs or intervals.

At zero frequency the lane 1 pair $a,a+6$ on $(a-1,a+6]$ contributes $2\mu(a)\mu(a+6)/(a(a+6))$ at the first split. The primes 31 and 37 give $+2/1147$. The prime 79 and $85=5\cdot17$ give $-2/6715$. A singleton has zero split contribution at every depth. In particular, 31 alone retains its entire squared cost $1/961$ at every frequency.

LaneFold.criterion proves that for nonnegative V, the PartnerBand source is equivalent to a signed split sum at most $V^2-\sum |z_d|^2$ on each required lane and interval. This is an equivalence, not an independent upper estimate. The conjugate here measures a phase difference. The signed clock for W uses sums of addresses and a separate mask. Passing to it requires another argument. No original cancellation estimate, principal window, RH or GRH is used.
