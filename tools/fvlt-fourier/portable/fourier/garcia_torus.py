"""Exact labelled phase addresses of a cyclic generalized Kloosterman sum."""

from collections import Counter
from math import cos, gcd, sin, tau, fsum

from engine import ToolError


def garcia_phase_torus(q=7, generator=2, a=1, b=1):
    """Return one sampled address, its full phase vector, and exact finite image size."""
    for label, value in (("q", q), ("generator", generator), ("a", a), ("b", b)):
        if type(value) is not int:
            raise ToolError("INVALID_ARGUMENT", f"{label} must be an integer")
    if not 2 <= q <= 61 or not 1 <= generator < q or gcd(generator, q) != 1:
        raise ToolError("INVALID_ARGUMENT", "Use 2 <= q <= 61 and a unit generator between 1 and q-1.")
    if not (0 <= a < q and 0 <= b < q):
        raise ToolError("INVALID_ARGUMENT", "Both addresses must be between 0 and q-1.")
    units = [1]
    u = generator
    while u != 1:
        units.append(u)
        u = u * generator % q
    inverses = [pow(u, -1, q) for u in units]
    teeth = [(a*u + b*v) % q for u, v in zip(units, inverses)]
    # The first tooth forces a = -b in the kernel. Every other tooth then
    # requires (v-u)*b = 0 mod q. The common annihilator has this size.
    fibre = gcd(q, *(v-u for u, v in zip(units, inverses)))
    counts = Counter(teeth)
    return {
        "kind": "garcia_phase_torus", "standing": "Exact finite phase addresses; numerical complex endpoint.",
        "q": q, "generator": generator, "a": a, "b": b,
        "units": units, "inverses": inverses, "teeth": teeth,
        "root_sum_terms": [[k, counts[k]] for k in sorted(counts)],
        "sum_approx": [fsum(fn(tau*k/q) for k in teeth) for fn in (cos, sin)],
        "input_pairs": q*q, "distinct_phase_tuples": q*q//fibre,
        "pairs_per_phase_tuple": fibre, "ambient_phase_circles": len(units),
        "product_one_for_all_pairs": sum(units) % q == 0,
    }
