# Signed interference across extension counts

[Lean](ChainSplit.lean) · [Replay](ChainSplit.log) · [Enumeration](split127.py) · [Outer measurement](ChainPhase.md)

The [Farey band](FareyRank.md) is unchanged. The diagonal is separate. For a distinct ordered pair let E count the two occupied outer sites. Opposite classes have E=0. All entries below retain the signed product and strip bonus. Counts in parentheses are ordered contacts.

n | diagonal | opposite E=0 | same E=0 | terminal E=1 | interior E=2 | W
---|---:|---:|---:|---:|---:|---:
40 | 11 (9) | 16 (40) | 8 (12) | −4 (16) | 8 (4) | 39
900 | 254 (201) | 100 (20200) | 40 (7256) | −12 (7248) | −128 (5496) | 254
2000 | 562 (447) | 32 (99904) | −302 (36436) | 10 (35700) | −50 (27322) | 252

## Two actual families with the same contrast

Group ascending contacts by gcd and positive step. At n=2000, gcd 1, rows (A,B,C) indexed by E=0,1,2 are (1,2,−17) at step 60 and (2,3,−16) at step 114. Both steps lock at s=2/3. Both have (A−C,B−C)=(18,19). Yet their totals are −14 and −11. Each row here uses one orientation, so the reversed row doubles its contribution to the ordered sum.

For a primitive cube root ω, the nonconstant reading A+ωB+ω²C is (A−C)+ω(B−C). Its conjugate adds no information about the common shift. This calculation concerns Fourier analysis on the three **extension labels**, distinct from changing the frequency on the actual site positions. Equal contrasts permit a common shift t that changes the sum by 3t. The energy identity separates this missing mode from both nonconstant modes. Bounding the latter alone cannot recover the total by inversion. This finite collision does not rule out a uniform estimate using further arithmetic.

## Endpoint constraint

At fixed h>0, sort each ascending edge (a,a+h) by the parity of floor(a/h). Two different starts of the same color cannot share an endpoint. This gives two separate matchings. Their union generally reuses sites, and so does pooling different steps. For example 901→907 and 901→913 use the same original start. Treating the two directions as one edge with doubled weight avoids paying twice for orientation. A simultaneous argument across all steps is still required.

Lean checks the finite split for any occupancy bounded by two, the exact contrast kernel and drift, real energy identity and fixed-step matching. Python checks membership against the lifted graph and computes the displayed integers. The uniform bound without endpoint reuse remains open independently of any original estimate, principal window, RH or GRH.
