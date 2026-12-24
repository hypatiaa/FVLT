# Opposite-route Gram blocks across the divisor atlas

For each N>0, use divisor vertices d|N ordered by division, or equivalently prime exponent vectors from 0 through the exponent in N. A route is any word of primes with product N. Time adds the current vertex before each multiplication, starting at 1. Keep the route index even if times collide. For odd N there is no integer half-turn. For even N=2m take every pair of routes whose times are t and t+m, earlier first. These are unwrapped times. Each pair contributes a block vvᵀ with v=(a,−b), using the signed weights in the earlier phase frame. The half-turn sign is the convention of RoutePhase.signed_remainder for z^m=−1. For real weights, evaluating this block on (1,1) gives the pair residual squared. Its two off-diagonal entries sum to −2ab. The sum of these entries over all pairs is the target. This is neither the energy of the coherent sum over all routes nor a matching of disjoint paths.

## Exact result

Gram900.lean imports RouteWeights. Matrix positivity permits both signs, including same-diagonal controls with total ±12 at 900 when time weights can vary freely. In the constrained experiment a=f(gcd(t,N)), b=f(gcd(t+m,N)), where 1 ≤ |f| ≤ 2. The real bounds include the signed grid {−2,−1,1,2}. This restriction is an explicit choice. The general route definition alone imposes no such restriction.

Let S count pairs with equal gcd and C pairs with differing gcd. With u=gcd(t,m), classify proves the two gcd values are u,u if 2u divides m, and u,2u in some order otherwise. Thus a single weight function works simultaneously. Set f(d)=1 when 2d divides m, 2 when d divides m but 2d does not, and −2 otherwise. Every stable pair gives −2 and every changing pair +8. These attain the pointwise upper bounds. extremum gives the exact maximum 8C−2S. forcedIff and routeCriterion give strict negativity for every admissible weighting exactly when S>4C. This is diagonal energy offset. Zero sum of the cross terms is a different condition. For example f≡1 gives all negative terms when there are pairs. 900 has five stable pairs and one changing pair, maximum −2. Removing the magnitude constraint changes this conclusion, as sharp shows.

## Moving between atoms

For N dividing cN, the upper divisor box embeds by d↦cd, preserving and reflecting division. For unrelated atoms use their least common multiple as common ambient atom. On the scaled subroute its clock is ct, its gcd label scales by c and its half-turn by c. If f_new(cd)=k f_old(d), the selected cross total scales by k². A prefix that reaches c adds its own clock offset. The half-turn survives, but gcd labels and weights may change. For example prepending 2 to the 900 routes moves 244 and 694 to 489 and 1389 at 1800. Both new gcds are 3, whereas the old gcds were 4 and 2. Contributions from new routes are also unconstrained. There is no automatic whole-atlas cancellation theorem.

## Verification

Lean 4.36.0 with Mathlib. From this directory use the parent route-clock project sources and Mathlib environment. Build RouteWitness, Four, Cube, RoutePhase and RouteWeights from the parent first, then Gram900, Atlas and Interaction in this order. Put the parent directory and this directory on LEAN_PATH. The logs are compiler and selected axiom checks only. No independent replay or verification of external enumerations is claimed.
