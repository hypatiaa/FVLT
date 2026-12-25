# Primitive four-site products

Continue from the [displacement moment](DISPLACEMENT.md). The prime-to-six Möbius coefficient is c(n). In a product of two displaced pairs the four sites are n, n+r, m and m+r. Removing common factors does not by itself yield the uniform signed estimate. Independent cancellation remains open.

## Finite comparison

For even shifts r from H up to but excluding 2H with H the integer square root of X, keep only pairs in the prime-to-six band with coprime endpoints and nonzero coefficients. Let D count those pairs. Among products of two such pairs with the same shift and four distinct sites, write F for the full signed sum and P for the part with four mutually coprime sites. Thus F−P counts signed products with a shared prime between pairs. F and D here use the restricted population.

P and F−P had opposite signs at eight of twelve cutoffs. At X=30013 both were positive, contributing 80298 and 3712 respectively. Both F and P had absolute value at most D in all twelve checks. The computations are external to Lean. The uniform estimate remains open.

## Lean 4.35.0 and kernel replay

### Four-site products and Möbius inversion

In the application each edge has coprime endpoints. Coprimality between edge products then selects four mutually coprime sites. The identity supplies no uniform cancellation bound.

- [Detect coprimality by common divisors](Incidence24.lean#L5) · [replay](Incidence24.log) — For positive a and b, sum the Möbius weights of their common divisors up to any limit at least a. The result is one for coprime inputs and zero otherwise.
- [Collect coprime pairs by divisor](Incidence24.lean#L16) · [replay](Incidence24.log) — For each divisor sum the signed weights of all labels divisible by it. Squaring each sum and weighting it by the Möbius function counts exactly the weighted ordered pairs with coprime labels.

### Energy by greatest common divisor

Group each pair by g equal to the greatest common divisor of the start and the shift. The group energy sums squared signed correlations over even shifts. The small-g estimate is open.

- [Partition the correlation exactly](Layers24.lean#L8) · [replay](Layers24.log) — Every positive shift r splits the signed correlation into layers indexed by divisors g of r.
- [Account for overlap between layers](Layers24.lean#L16) · [replay](Layers24.log) — If each shift has at most K divisors and H is positive, the full moment is at most K times the sum of the layer energies.
- [Sum inverse squares from one](Layers24.lean#L32) · [replay](Layers24.log) — For a positive integer b the sum of reciprocal squares through b is at most two.
- [Transfer a uniform layer estimate](Layers24.lean#L39) · [replay](Layers24.log) — If each layer costs at most B/g² and each shift has at most K divisors, the full moment is at most 2KB. Establishing this layer estimate is a separate obligation.
- [Count distinct multiples](LayerTail24.lean#L4) · [replay](LayerTail24.log) — Distinct positive multiples of g through X number at most floor(X/g).
- [Count available starts in one layer](LayerTail24.lean#L14) · [replay](LayerTail24.log) — The absolute correlation in layer g for a single shift is at most floor(X/g), by counting possible starts.
- [Bound energy by two counts](LayerTail24.lean#L32) · [replay](LayerTail24.log) — For positive H the layer energy is at most floor(2H/g) times floor(X/g) squared. Only shifts divisible by g can contribute.
- [Control the large-divisor energy tail](LayerTail24.lean#L59) · [replay](LayerTail24.log) — For positive H and 1 ≤ T ≤ 2H, the sum of layer energies over T < g ≤ 2H is at most 2HX²/T². The small layers still require a signed estimate.
