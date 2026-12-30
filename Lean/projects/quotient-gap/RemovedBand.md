# A linear bound for the removed square across every refresh

**Hand theorem.** Write f for the initial signs, g for the survivors and p = f−g for all removed signs under [gap refresh](GapRefresh.md). For every translation of the physical strip, the sum of absolute values of the individual two-pair mixed differences for p is at most 96n, counting ordered pairs of removals. Hence |W(p)| ≤ 96n. Every consecutive band of the [successive conductors](SuccessiveClock.md) of p costs at most 192n in absolute signed sum. This covers all removal widths and sweeps at once. The result also holds for subsets and arbitrary initial signs under the same rule.

**Remaining problem.** With B the symmetric bilinear product form and W(x) = B(x,x),

    W(g) = W(f) − 2B(p,f) + W(p).

Only the last term is bounded here. The signed combination W(f) − 2B(p,f) still needs an independent bound. No original form estimate, principal window, RH or GRH enters the proof.

## Count both ends of each interaction

All sites lie in (n,√3 n]. For width h = 2^i, each removed pair consists of an anchor with frozen nearest distance greater than h and a partner at distance at most 2h. The signs are opposite. Both sites are deleted permanently. Call each such signed pair a dipole.

1. **Pack all scales above h together.** Let A_i count dipoles of width at least h. Take two such anchors in chronological order. The later one was present when the earlier nearest distance was frozen, including within the same sweep. Their separation exceeds h. The interval has length less than n, giving A_i ≤ 1 + n/2^i. There are at most n possible powers of two up to n. Summing gives Σ A_i ≤ 3n.
2. **Fix a second dipole and slide the first.** The mask H has period six, radius one and half endpoints as in [physical phases](PhysicalFold.md). For each fixed second site y and shift s, H(z(x)+z(y)+s) varies over a phase interval shorter than four as x traverses the site band. Three consecutive discontinuities span six. Thus at most two boundary positions in x matter. The same holds for a fixed monotone unwrapped clock with phase span less than four, including the balanced rank construction. Interpolate monotonically between ticks for this argument.
3. **Pay for a boundary once at width h.** A dipole of width h can see a given boundary only when its anchor is at distance at most 2h from that boundary. At most four such anchors fit because the anchor separation is strictly greater than h. This bound includes equality at a boundary. Half weights cost at most one per crossing. For one second endpoint, summing the absolute first differences over all width-h dipoles costs at most eight. For the two endpoints together it costs at most sixteen.
4. **Sum by the smaller width.** Let V_ij sum the signed mixed differences over dipoles of widths 2^i and 2^j. For dipoles with endpoints a,b and c,d the mixed difference up to sign is

       K(a,c) − K(b,c) − K(a,d) + K(b,d).

   The kernel is K(x,y) = 1 + H(z(x)+z(y)+s). Its constant disappears. For fixed i sum the absolute mixed differences over j ≥ i. Step 3 gives at most 16 A_i. Symmetry costs at most a factor two, so the total is at most 32 Σ A_i ≤ 96n. The diagonal is included. Doubling the triangle is only an upper bound. The exact count includes same-width entries once.

Each original site belongs to at most one removed pair. No new matching is purchased in a later sweep. An ordered quadratic interaction uses two dipoles and each such entry is assigned once. This is not a claim that each site occurs in only one matrix entry.

The [candidate independent-conditions argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/IndependentConditions.lean#L134-L146) combines a packing condition with a single aggregate allowance. Here the useful packing is the whole tail of anchor widths. Paying total span separately at each scale would introduce a logarithm. There is no appeal to an analytic crossing theorem or to independence of Möbius signs.

## Fourier transfer

The sign sum of p is zero. A folded mask is a probability average of translates of H. Each translated reading has absolute value at most 96n, hence so does each fold. The signed sum over a contiguous sequence of exact conductors 3·2^j telescopes to the difference of two folds, with the constant reading zero. This gives 192n, with 96n sufficient for a band starting at conductor three. This does not bound a sum of absolute values over all conductors. It also does not transfer the zero mean of p to g.

## Worked lattice

The [script](drop78_check.py) evaluates the original form by integer prefix sums, reconstructs every removed mixed difference and checks every cyclic translation on the [balanced clock](GainBand.md). The columns below give X = B(p,g), R = W(p), and W(f) = W(g)+2X+R.

| n | Pairs | Σ A_i over occupied widths | W(f) | 2X | R | W(g) | Maximum absolute shifted R |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 900 | 55 | 72 | 254 | −4 | 4 | 254 | 22 |
| 2045 | 146 | 232 | 159 | −24 | 0 | 183 | 51 |
| 4096 | 280 | 430 | −73 | −48 | 39 | −64 | 59 |
| 10000 | 704 | 1114 | 1346 | −32 | −10 | 1388 | 88 |

At 900 the 12,288-tick clock gives maximum absolute consecutive band 233/32. The sum of absolute dipole differences at shift zero is 28, while the signed result is 4. At 2045 the zero-shift result vanishes even though a translation reaches 51. See the [complete table](drop78.csv) for the signed digits from highest conductor down.

[Lean](RemovedBand.lean) and [Nucleus replay](RemovedBand.log) check the four-anchor obstruction, finite geometric sum, tail and triangle budgets, fold and band inequalities, and algebraic transfer. The anchor packing, crossing interpretation and identification with the conductor differences above are hand arguments. The exact Python checks are separate. The unresolved term involves a full site against a dipole, where the second endpoint subtraction used in step 3 is unavailable.
