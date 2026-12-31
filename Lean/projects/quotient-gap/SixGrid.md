# Six slots and the signed lane

[Lean](SixGrid.lean) · [Replay](SixGrid.log) · [Six-slot inequalities](FockResidual.md) · [Prime order](PrimeLanes.md) · [Frequency grid](LaneGrid.lean)

For each half-open interval and frequency, put each site d in the unique pair of classes r = d mod 1260 and i = floor(d/1260) mod 6. Its fine residue is r + 1260i modulo 7560. Sum the complex lane signal in each slot, including empty slots as zero. The direct estimate charges each cell once and requires nonnegative amplitude bounds summing to V. No endpoint matching is used. Energy expansion counts interactions algebraically and gives no license to spend a site once for every interaction.

## Exact accounting

Using exact norms of the even and odd group sums makes the binary estimate exact by the parallelogram identity. With those inputs the minimum simply returns the cell energy. Instead, charge uses sums of individual norms for the parity bounds and the squared total of norms for the triangle estimate.

For any path from 6 to 1260 let E be the squared lane magnitude, D the sum of the negative parts of the split contributions and S the sum over residues of the excess charge above the true cell energy.

- Clipped fee = E + D + S.
- Signed fee = E + S.
- S lies between zero and the sum of omitted conductor-six contrasts in the normalization of FockResidual.

Thus order can affect the clipped loss. It cannot improve the signed fee at fixed endpoints.

## A strict gap on actual Möbius data

On (18,36] at frequency zero in lane 5, the signal sums to −1/23 − 1/29 + 1/35. Its square is below (1/18)². The sum of the three individual squares exceeds (1/18)² and is a lower bound for every clipped fee. Keeping the negative splits repairs this example for every order ending at 1260 because the sites occupy only slot zero in their respective cells. This is a single interval test. It does not refute a uniform estimate.

## What remains

For all admissible intervals and both lanes, a signed fee at most V² at every integer k with |k| ≤ K yields the real band bound (1 + log(2)/2)V. No original cancellation estimate, principal window, RH or GRH enters the transfer. Proving the sample budget independently is still open. Measuring E and setting the budget from it would be circular. A useful next test needs independent control of the signed cross-cell terms together with the within-cell excess on intervals containing multiple occupied slots.
