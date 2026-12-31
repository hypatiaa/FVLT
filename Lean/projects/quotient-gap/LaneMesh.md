# Testing both ends of a prefix gap

[Lean](LaneMesh.lean) · [Kernel replay](LaneMesh.log) · [Frequency grid](LaneGrid.md) · [Diagnostic](mesh110_check.py) · [Rows](mesh110.csv)

For either twisted prefix P from LanePeel and $a\le n\le b$, Lean proves

$$
2|P(n)|\le |P(a)|+|P(b)|+\sum_{a<d\le b}|\mu(d)|.
$$

The estimate from a uses $(a,n]$ and the estimate from b uses $(n,b]$. Their masses add exactly. For a nonnegative slope M, check both endpoints against their own targets. If there is an interior integer, require the right side above to be at most $2M(a+1)$. This suffices for every interior endpoint simultaneously. Each frequency can have its own cover. LaneMesh.band combines such covers at integer frequencies with the continuous transfer.

This argument uses a disjoint partition inside one gap for one target. It gives no global endpoint matching for the product. The general theorem permits covers to overlap. A common endpoint between adjacent gaps is one cached reading.

## Finite diagnostic outside Lean

For K = T = 900 and N = 1800 we tested the two channels at every integer frequency from 0 to 900 and all prefix ends from 901 to 1800. The bisection test compares endpoint magnitudes with the gap mass. The control replaces that mass with the entire gap length. Every decision agreed with full enumeration in floating point.

| M | Passing frequencies out of 901 | Full ends | Length test | Squarefree test |
|---|---:|---:|---:|---:|
| 0.05 | 837 | 753300 | 17854 | 11469 |
| 0.10 | 900 | 810000 | 7456 | 5238 |
| 0.15 | 901 | 810900 | 5032 | 3647 |

Counts are distinct frequency and endpoint combinations on passing frequencies, each reading both channels. The script computes full arrays for validation. These counts do not measure runtime or the cost of computing a prefix. A negative count in the CSV denotes rejection. At slope 0.10 only frequency 246 failed. The character channel reached approximately 0.101960447 at endpoint 1006.

## Why this still misses the product saving

With U = T = 900 and J = 1 the additive allowance in LanePeel is $2700/901$. LaneMesh.cutoff900 proves that even with zero input slope the resulting grid allowance exceeds the required product budget for $R,F\ge1$. This rules out using this particular allowance at those parameters. It does not rule out a sharper direct estimate on the same data. The growing-scale savings and global cancellation are open. No principal window, original bound, RH or GRH enters the argument.
