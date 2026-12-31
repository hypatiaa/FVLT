# From integer frequencies to the real band

[Lean](LaneGrid.lean) · [Replay](LaneGrid.log) · [Two input estimates](LanePeel.md) · [Changing refinement order](PrimeLanes.md)

For an integer K at least zero, suppose the two twisted prefix estimates of LanePeel hold at each of $0,1,\ldots,K$, uniformly for every integer prefix end above T through N, with slope M. Take $N\le 3^J T$. For every real $|t|\le K$, both mod-six lanes in PartnerBand.Source have the common bound

$$
(1+\tfrac12\log 2)\left(\tfrac{15}2 M+\frac{(J+2)T}{U+1}\right).
$$

The constant is independent of the target accuracy. For a real band take K to be its ceiling. At K = 900 this reduces coverage of the full interval from −900 to 900 to 901 frequencies. It still requires all the prefix ends at each frequency.

## Why there is no log N loss

Write $t=s+u$ and rotate the partial sum at s by the phase at the last site b. When the upper endpoint advances one step, the new site cancels exactly in the difference. Each old prefix costs at most V times the chord between adjacent phases. Bound that chord by $|u|(\log(n+1)-\log n)$ and telescope from $a+1$ through b. The resulting error is at most $V|u|\log(b/(a+1))$. The dyadic condition $b\le 2a$ and nearest integer choice give the stated factor. Real coefficients allow conjugate reflection, including zero.

These are overlapping prefixes with a telescoping variation budget. No disjoint matching of underlying factor endpoints follows. LaneAbel compares weight choices, LaneTail controls fine refinements, and PrimeLanes shows that all orders reaching the same final modulus give the same cumulative signed interference. None supplies the two sampled input estimates. The uniform saving as the band grows and the signed bound for W remain open. The transfer assumes neither the original cancellation bound, the principal window, RH nor GRH.
