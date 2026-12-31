# One progression bound controls every signed depth block

[Lean](StarLane.lean) · [Kernel replay](StarLane.log) · [Exact arithmetic example](star113.py) · [Product transfer](SlotPower.md)

## External input

Use [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Lemma 3.2 and (3.1), p. 27](https://arxiv.org/pdf/2411.05770v2#page=27). At scale a ≥ 3 the starred maximum covers the intersection of (a,b] with any residue class for b ≤ 2a. The zero residue can use representative q. For μ the lower frequency cutoff is zero. For any fixed polynomial band and desired fixed inverse-log power, take the lemma's parameter A large enough for both the band and the logarithmic loss. There is no separate factor of the modulus in the resulting absolute bound. This supplies Star for each eligible interval. Empty progressions vanish.

This published estimate remains external. The Lean theorem assumes a common bound E on the absolute twisted reciprocal sums over the residue classes of that interval. It does not prove the external estimate.

## Two consequences

For each modulus divisible by six, a cell lies entirely in the marked lane or entirely outside it. This gives the Fine hypothesis at 7560 on the corresponding frequency range. For the depth chain $q_j=6\cdot 2^j$, let $H_j$ be the sum of squared cell magnitudes. Each site enters one cell at each fixed depth, so the sum of cell magnitudes is at most the original absolute mass, which is at most one. Hence

$$0\le H_j\le E,\qquad
\left|\sum_{k=i}^{j-1}\mathrm{splitCost}_k\right|=|H_i-H_j|\le E.$$

The bound has no factor counting levels or residue classes. It is E, not E². A desired V² budget here needs E ≤ V². The separate fixed-slot transfer incurs its own constants. Telescoping retains the signs without assigning each depth a fresh supply of endpoints. This does not give a matching of disjoint endpoints across all pairs or a bound on total absolute variation.

## Worked lattice

On (900,1800] at t = 0, the largest unmarked absolute residue sum is about 0.01321746 at 7 modulo 11. The script checks all moduli through 900, after which every nonempty cell is a singleton. It uses a common integer denominator before displaying decimals. Eight splits go from modulus 6 to 1536.

| Lane | Signed change | Sum of absolute changes | Largest absolute contiguous change |
|---|---:|---:|---:|
| 1 | −0.0000385712 | 0.000147340 | 0.0000818065 |
| 5 | −0.0000670280 | 0.0000720035 | 0.0000686581 |

These finite checks are separate from the Lean proof. The maximum is loose here. The global signed product bound for W(g) remains open. No original cancellation bound, principal window, RH or GRH enters the transfer.
