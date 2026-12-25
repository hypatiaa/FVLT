# Layerwise displacement bounds

Continue from [primitive products](PRIMITIVE.md). S_g(r) sums c(n)c(n+r) over X/2 < n ≤ X−r with gcd(n,r)=g. The coefficient c is Möbius restricted to integers coprime to six. Over even shifts H ≤ r < 2H, E_g sums S_g(r)².

With H comparable to √X and T comparable to the fourth root of X, the transfer would give an absolute shift sum of order X^(5/4) if E_g ≤ CX²/g² held through T with a uniform C. The choice of scales is a written inference. The small-layer premise and coverage of other scales remain open.

Eleven finite cutoffs gave g²E_g ≤ XH through the chosen T in each case. The unsigned primitive moment exceeded X² in all eleven cases. These observations are external to Lean.


## Lean 4.35.0 and kernel replay

### Summing shifts one gcd layer at a time

The transfer avoids the maximum divisor count in the absolute shift sum. It assumes the small-layer energy estimate. Uniform independent cancellation remains open.

- [Skip shifts outside the layer](Support25.lean#L6) · [replay](Support25.log) — A layer with gcd g contributes zero whenever g does not divide the shift.
- [Use only shifts divisible by g](Support25.lean#L12) · [replay](Support25.log) — The squared absolute sum in layer g is at most its energy times 2H/g, because at most that many shifts can contribute.
- [Sum the inverse three-halves weights](Support25.lean#L35) · [replay](Support25.log) — Through b ≥ 1, the sum of g to the power −3/2 is at most 3 − 2/√b.
- [Bound the cost of a small layer](Transfer25.lean#L4) · [replay](Transfer25.log) — If layer energy is at most B/g² then its absolute sum is at most √(2HB) divided by g to the power 3/2.
- [Count the large layers directly](Transfer25.lean#L14) · [replay](Transfer25.log) — For each positive layer g the absolute sum is at most 2HX/g² by counting multiples.
- [Combine the layers after taking absolute values](Transfer25.lean#L25) · [replay](Transfer25.log) — The absolute shift sum is at most the sum of layer costs through 2H.
- [Remove the maximum divisor count](Transfer25.lean#L36) · [replay](Transfer25.log) — Assume E_g ≤ CX²/g² through T, with 1 ≤ T ≤ 2H and C nonnegative. Then the absolute shift sum is at most 3√(2HCX²) + 2HX/T.

### Twisting the signs modulo three

The twist preserves layer energy. This symmetry does not prove a uniform energy bound.

- [Read the shift modulo three](Twist25.lean#L6) · [replay](Twist25.log) — Twisting both endpoints of a supported pair leaves their product unchanged at shifts divisible by three and reverses it otherwise.
- [Take the same sign out of a layer](Twist25.lean#L26) · [replay](Twist25.log) — Every pair in a given shift gets the same multiplier, so the entire layer sum gets it too.
- [The twist preserves every layer energy](Twist25.lean#L33) · [replay](Twist25.log) — Squaring eliminates the common sign. Summing over shifts recovers the original layer energy.

### The cost of forgetting signs

The lower bound assumes enough unsigned pairs. The progression counts and asymptotic sieve argument remain outside Lean.

- [Count unsigned primitive pairs](Unsigned25.lean#L7) · [replay](Unsigned25.log) — The square of the total number of supported coprime pairs is at most H times the sum of squared counts by shift.
- [A dense population costs energy](Unsigned25.lean#L12) · [replay](Unsigned25.log) — If there are at least aXH unsigned pairs with a nonnegative, their energy is at least a²X²H.
- [Price exclusions in the sieve](Unsigned25.lean#L20) · [replay](Unsigned25.log) — For nonnegative A and B and L at least four, the displayed sum of exclusion allowances costs at most three quarters of AB plus the harmonic and endpoint terms.
