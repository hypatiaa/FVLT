# Adaptive lane bounds and six-slot residual energy

[AdaptiveLanes.lean](AdaptiveLanes.lean) · [Adaptive replay](AdaptiveLanes.log) · [FockResidual.lean](FockResidual.lean) · [Joint replay](FockResidual.log) · [PrimeLanes](PrimeLanes.md)

## Where the estimates fit

These modules give a finite upper bound for the squared magnitude of one twisted Möbius lane. They extend the residue energy approach of [LaneFold](LaneFold.md), [LaneTail](LaneTail.md) and [LaneAbel](LaneAbel.md). They require no RH, GRH or principal-window estimate.

On one residue modulo six in an interval, set $z_d=\mu(d)\exp(-it\log d)/d$. Write $H(q)$ for the sum of squared magnitudes of the totals in each residue modulo $q$. Then $H(6)$ is the squared lane magnitude. To use these bounds for the moving-window source one still has to prove that the right-hand side below is at most $V^2$ uniformly on every required lane, interval and frequency.

## 1. What order can change

For a path of multiplicative refinements from 6 to $m$, charge the positive part of each split $H(q)-H(qp)$. Call the sum of these charges $B$. The signed sum is always $H(6)-H(m)$. Changing the order affects the cost of discarding negative contributions.

- `AdaptiveLanes.fixed_endpoint` and `noClipping` express the two accounting identities.
- `upper`, `adaptive_bound` and `best_order` justify the upper bound and minimization over a nonempty finite family of paths with common endpoint.
- `support_upper` and `adaptive_support` bound the remainder by summing squared absolute masses per class.
- `strict_example` verifies that on lane 5 of (18,36] at zero frequency, the orders 2357 and 3257 have charges 24/23345 and zero respectively. Both end at 1260. The terminal energy is still due.

## 2. Tightening the remainder

Inside each occupied class modulo 1260, fold the quotient index modulo six, retaining gaps. This uses information at modulus 7560. Write the six complex totals as $a,b,c,d,e,f$. The contribution of this class is $D=|a+b+c+d+e+f|^2$.

For the six-point Fourier transform divided by six, let $Q_j$ be 36 times the sum of squared coefficient magnitudes in the bins of exact conductor $j$. This is a one-particle occupation interpretation. The Lean development uses explicit quadratic contrasts. With $\Delta(u,v,w)=|u-v|^2+|v-w|^2+|w-u|^2$ they are

$$
Q_2=|a-b+c-d+e-f|^2,\quad
Q_3=\Delta(a+d,b+e,c+f),\quad Q_6=\Delta(a-d,e-b,c-f).
$$

`FockResidual.six` proves $D+Q_2+Q_3+Q_6=6\sum |y_j|^2$ for the six slots $y_j$. Dropping the nonnegative $Q_6$ yields a partial upper bound. `two` gives a complementary bound using even and odd mass bounds and the binary contrast. `best_valid` takes the minimum with the grouping bounds, given the mass hypotheses and a valid six-group bound. `group_triangle` supplies a generic grouping inequality.

`FockResidual.combined` accepts any valid family of residual bounds $U_r$ and proves the transfer

$$
H(6)\le B+\sum_{r=0}^{m-1}U_r.
$$

The generic Lean result still needs the concrete quotient-folding map and its mass hypotheses instantiated for the actual lane. The DFT interpretation and scan are outside the Lean replay.

## 3. Finite diagnostics

132 cases use both lanes, intervals $(a,2a]$ with a in {60,120,240,480,900,960,1920,3840,7680,15360,30720} and frequencies {0,1,5,20,100,500}. Each case is divided by its diagonal energy. The charges and residuals below are dimensionless.

| Quantity | Mean | Maximum |
|---|---:|---:|
| Positive charge, best fixed mean order 7532 | 0.304294 | 2.278403 |
| Positive charge, optimal of 24 per case | 0.178236 | 2.278403 |
| Original residual support bound | 4.387808 | 21.611293 |
| Stronger grouping control | 1.247900 | 1.892899 |
| Grouping and both conductor bounds | 1.125932 | 1.611475 |
| Actual residual | 0.992171 | 1.142365 |
| Optimal charge plus original support bound | 4.566044 | 22.988749 |
| Optimal charge plus improved residual bound | 1.304167 | 3.278403 |

The conductor estimates cut the mean by 9.8% relative to the stronger grouping control. All 60 multisite cases improved. The other 72 were already exact. Nineteen matched sign shuffles averaged 1.132039 for the improved residual. The evidence supports a general finite improvement. It does not establish any special Möbius saving.

## 4. Next proof obligation

Compare with [LanePeel](LanePeel.md), [LaneGrid](LaneGrid.md) and [LaneMesh](LaneMesh.md). Those address twisted prefixes and frequency or endpoint coverage. The bound here targets reciprocal-weighted residue energy. A direct substitution into the two-sided prefix test would require a separate transfer. In particular, the full six signed totals already determine D. A useful advance would bound the required contrast or mass summaries independently, with the cost of the finer modulus and uniformity in frequency explicit. Choosing the best order after evaluating all signed terms is only a finite diagnostic.

## Replay

Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. From this directory with that Mathlib build on LEAN_PATH, in a clean checkout.

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for mod in PrimeLanes AdaptiveLanes FockResidual
do
  lean -o "$mod.olean" "$mod.lean"
  leanchecker "$mod"
done
```

The checked declarations listed in the logs report only propext, Classical.choice and Quot.sound.

| Source | SHA-256 |
|---|---|
| PrimeLanes.lean | `892c016f30440b31696501d68fabdaa11c0d13127d265710ee8d0282e779a135` |
| AdaptiveLanes.lean | `7eb93c080e607dbebf33f82e9747a2a64fda9e83479cdf11f52c670e20a9c0e7` |
| FockResidual.lean | `6b013b006eaa486b28009e7a7a08aec728a5fca76455674bc782443444b42cc2` |
