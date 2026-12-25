# Square-root displacement

Write c(n) for the Möbius function restricted to integers coprime to six, zero elsewhere. Sum c(n)c(n+r) over X/2 < n ≤ X−r to get S(r). On even shifts in [H,2H), Q is the sum of S(r)². For H comparable to √X the four-distinct-site upper bound F ≪ε X^(3/2+ε) would yield a sum of absolute correlations ≪ε X^(1+ε/2). This hypothesis and independent cancellation remain open. No principal window is assumed.

At 14 finite cutoffs with H the integer square root of X, Q stayed below twice the diagonal. It exceeded the diagonal in four cases. At X=1048787 the diagonal was 49486982, overlapping terms added 18048 and four distinct sites added 2712634. These are external computations. The Lean checks below concern the identities and estimates, without certifying the data.

## Lean 4.35.0 and kernel replay

### Four distinct sites in the displacement moment

Compare even shifts r in [H,2H) for the band X/2 < n ≤ X of length N. A uniform upper estimate for the signed four-site term remains open.

- [Count the even shifts](Displacement23.lean#L22) · [replay](Displacement23.log) — There are at most H even shifts in this block.
- [Expand the correlation squares](Displacement23.lean#L12) · [replay](Displacement23.log) — The second moment Q equals the diagonal plus all ordered products with distinct starting sites.
- [Bound the diagonal](Displacement23.lean#L30) · [replay](Displacement23.log) — For entries of absolute value at most one the diagonal costs at most HN.
- [Separate the repeated sites](FourSites23.lean#L12) · [replay](FourSites23.log) — Two different starting positions can give overlapping pairs. Separate them from the products involving four distinct sites.
- [At most two overlaps per pair](FourSites23.lean#L24) · [replay](FourSites23.log) — Only the starts i+r and i−r can share an endpoint with the pair starting at i. Overlaps cost at most 2HN.
- [Isolate the four-site sum](FourSites23.lean#L60) · [replay](FourSites23.log) — Removing all repeated sites changes Q by at most 3HN. The signed contribution F from four distinct sites still needs an upper bound.
- [Transfer the second moment](Displacement23.lean#L25) · [replay](Displacement23.log) — The square of the sum of absolute correlations is at most H times Q.
- [From four sites to an absolute bound](FourSites23.lean#L66) · [replay](FourSites23.log) — If F ≤ K, the square of the sum of absolute correlations is at most H(3HN+K).
- [Apply the estimate to Möbius signs](ActualBand23.lean#L12) · [replay](ActualBand23.log) — The transfer holds for the actual prime-to-six band. An upper bound K for F is still a hypothesis.

### Extreme shifts and large common divisors

For H comparable to √X, a cutoff near X^(1/4) gives an O(X^(5/4)) count on the large-divisor part of the pair sum. This leaves the small-divisor contribution open.

- [Bound each signed entry](ActualBand23.lean#L7) · [replay](ActualBand23.log) — The Möbius coefficient restricted to integers coprime to six has absolute value at most one.
- [Price the last shifts](Displacement23.lean#L47) · [replay](Displacement23.log) — The sum of absolute correlations over shifts from max(0,N−t) through N−1 is at most t(t+1)/2.
- [Control the far edge of the band](ActualBand23.lean#L16) · [replay](ActualBand23.log) — For the Möbius band the same bound applies to all tail shifts. Taking t equal to the integer square root of X costs at most X.
- [Cover by common multiples](DivisorTail23.lean#L7) · [replay](DivisorTail23.log) — For a common divisor d above T, the start and the shift are multiples of d. Their quotients fit in a box with sides at most X/d and 2H/d.
- [Sum the inverse squares](DivisorTail23.lean#L23) · [replay](DivisorTail23.log) — From T+1 through b the reciprocal squares sum to at most 1/T−1/b for positive T ≤ b.
- [Bound the union of boxes](DivisorTail23.lean#L35) · [replay](DivisorTail23.log) — At most 2XH/T pairs have a greatest common divisor above the positive cutoff T.
- [A saving for large common divisors](ActualBand23.lean#L21) · [replay](ActualBand23.log) — The sum of absolute pair contributions for even shifts and greatest common divisor above T is at most 2XH/T. This count makes no use of signs.

### Primitive factors of a displaced pair

The common factor enters squared. Signs of the primitive product still need arithmetic control. Independent cancellation remains open.

- [Multiply prime-to-six coefficients](Primitive23.lean#L4) · [replay](Primitive23.log) — For coprime factors the coefficient of the product is the product of the coefficients. A common prime forces the coefficient of the product to vanish.
- [Separate the common factor](Primitive23.lean#L14) · [replay](Primitive23.log) — For coprime a and b, c(ga)c(gb) equals c(g)² c(ab) if g is coprime to ab and is zero otherwise.
- [Remove the greatest common divisor](Primitive23.lean#L18) · [replay](Primitive23.log) — Take g equal to the greatest common divisor of n and n+r. Dividing both sites by g produces the coprime pair to which the factorization applies.
