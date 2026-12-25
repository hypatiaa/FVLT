# Directional energy bounds across heights

Continue from [signed balance](BALANCE.md). The 36 coordinates record folded signed populations. Write v for the previous imbalance, M for migration on shared sites, A for arrivals and D for departures. The next vector is v + M + A − D. U is the next unresolved count before exchange.

## Finite observations

Across 243 sampled rows and eight transitions per row at each stride, the separate norm test certified 798 of 1944 unit steps and no steps of length 256. Grouping v + M and A − D certified 850 and 507 respectively. The next energy actually met its budget in 876 and 916 cases. The mixed term was positive in 603 and 933 cases. These tests use signed flux data and no principal window.

The example uses height 330785, stride 256 and row 26261. The table counts and sieve extraction are external computations. The replay checks literal vectors and general theorems. A uniform arithmetic bound and positive payment remain separate open obligations.

## Lean 4.35.0 and kernel replay

### Migration, arrivals and departures

These are sufficient bounds on signed energy. Uniform independent cancellation remains open.

- [Charge the three changes separately](FluxBound.lean#L25) · [replay](FluxBound.log) — Add the lengths of migration, arrivals and departures to the previous length. This bounds the new length.
- [Compare the sum with the next budget](FluxBound.lean#L32) · [replay](FluxBound.log) — If that total fits below the square root of the next budget and the update is exact, the new energy fits.
- [Identify changes by site](FluxBound.lean#L39) · [replay](FluxBound.log) — Shared sites contribute their change. Entering sites add their new value and departing sites subtract their old value. The norm test is a hypothesis.
- [Count bounded events](ArrivalBound.lean#L4) · [replay](ArrivalBound.log) — If each event has length at most c, the total length is at most the event count times c.
- [Pay twice for migration](ArrivalBound.lean#L17) · [replay](ArrivalBound.log) — Assume migration costs at most twice its count and each other group costs at most its count. If these charges fit alongside the previous length, the update fits.
- [Withhold the signs of arrivals](ArrivalBound.lean#L26) · [replay](ArrivalBound.log) — Measure retained sites at the new height. Add one per arrival with length at most one. If this fits below the square root of the budget, the new energy fits.

### Directional recovery across heights

At stride 256 the directional test caught 5 of 101 recoveries from above the next budget. This finite count comes from a separate computation. Lean checks the implications and the supplied example vectors. Uniform independent cancellation remains open.

- [Expand the displacement energy](FluxDirection.lean#L5) · [replay](FluxDirection.log) — The squared length of the update equals the three component energies plus twice the signed sum of their pairwise inner products.
- [When do the three changes compensate?](FluxDirection.lean#L13) · [replay](FluxDirection.log) — Their combined energy stays within the sum of their separate energies exactly when the mixed term is nonpositive.
- [Keep migration with the old imbalance](FluxDirection.lean#L16) · [replay](FluxDirection.log) — The length after migration plus the length of arrivals minus departures bounds the new length and never exceeds the separate norm bound.
- [Certify the new energy](FluxDirection.lean#L26) · [replay](FluxDirection.log) — If the two grouped lengths together fit below the square root of the next budget, the new energy fits.
- [Why the separate norm test misses recoveries](FluxDirection.lean#L32) · [replay](FluxDirection.log) — Passing the separate norm test requires that the previous energy already fit the next budget.
- [A recovery despite reinforcement](FluxExample.lean#L10) · [replay](FluxExample.log) — On the supplied vectors the mixed term is positive at 26. Energy falls from 70,481 to 51,802. Extraction of those vectors from the sieve remains outside the proof.
- [Two bounds disagree at 67,171](FluxExample.lean#L13) · [replay](FluxExample.log) — The directional bound passes with lengths at most 224 and 31. The separate norm bound fails because the previous energy exceeds 67,171.
