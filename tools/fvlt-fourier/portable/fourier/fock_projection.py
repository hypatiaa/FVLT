"""Degreewise orthogonal projection in ordered-tuple Fock coordinates."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial, gcd, prod

from engine import _require_int
from transfer import gaussian_scalar_reader, invalid


EVIDENCE = ("https://github.com/hypatiaa/FVLT/tree/"
            "de3eb33e2eb9fe8c04872e907202dcb492f8be8d/"
            "Lean/projects/one-particle-fock/degreewise-projection")
SCALAR = {"type": ["integer", "string"], "description": "Exact integer or rational p/q."}
PERIOD = {"type": "integer", "minimum": 1, "maximum": 1_000_000}
PROPERTIES = {
    "n1": PERIOD, "n2": PERIOD,
    "terms": {"type": "array", "maxItems": 1024,
              "description": "Ordered primitive dual CRT labels. Duplicate rows add. Supply every simultaneous slot permutation with the same coefficient.",
              "items": {"type": "object", "additionalProperties": False,
                        "required": ["labels", "re"],
                        "properties": {"labels": {"type": "array", "maxItems": 16,
                                                  "items": {"type": "integer", "minimum": 0}},
                                       "re": SCALAR, "im": SCALAR}}},
    "omitted_norm": {**SCALAR, "description": "Optional upper bound on the omitted input norm, in norm units."},
}


def orbit_size(labels):
    """Number of distinct orderings of this multiset."""
    return factorial(len(labels)) // prod(factorial(c) for c in Counter(labels).values())


def fock_degreewise_projection(n1, n2, terms, omitted_norm=None):
    for n, name in ((n1, "n1"), (n2, "n2")):
        _require_int(n, name, 1, 1_000_000)
    if gcd(n1, n2) != 1:
        invalid("Periods must be coprime")
    if not isinstance(terms, list) or len(terms) > 1024:
        invalid("Expected up to 1024 ordered coefficient rows")
    scalar = gaussian_scalar_reader()
    bound = None if omitted_norm is None else scalar(omitted_norm)
    if bound is not None and bound < 0:
        invalid("omitted_norm must be nonnegative")

    coefficients = {}
    for row in terms:
        if not isinstance(row, dict) or not {"re", "labels"} <= row.keys() or row.keys() - {"re", "im", "labels"}:
            invalid("Each row needs labels and re, with optional im")
        labels = row["labels"]
        if not isinstance(labels, list) or len(labels) > 16:
            invalid("Expected up to 16 particle labels per ordered tuple")
        for k in labels:
            _require_int(k, "label", 0, n1*n2 - 1)
            if gcd(k, n1*n2) != 1:
                invalid("Every label must be primitive at the product period")
        key = tuple(labels)
        re, im = coefficients.get(key, (0, 0))
        coefficients[key] = (re + scalar(row["re"]), im + scalar(row.get("im", 0)))

    # Check simultaneous symmetry on the sparse input, including implicit zeros.
    counts = Counter()
    values = {}
    sums = {}
    input_energy = defaultdict(Fraction)
    inv2, inv1 = pow(n2, -1, n1), pow(n1, -1, n2)
    for labels, z in coefficients.items():
        if not any(z):
            continue
        ordered = tuple(sorted(labels))
        if values.setdefault(ordered, z) != z:
            invalid("Simultaneous permutations must have identical coefficients")
        counts[ordered] += 1
        left = tuple(sorted(k*inv2 % n1 for k in labels))
        right = tuple(sorted(k*inv1 % n2 for k in labels))
        a, b = sums.get((left, right), (0, 0))
        sums[left, right] = a + z[0], b + z[1]
        input_energy[len(labels)] += z[0]**2 + z[1]**2
    if any(count != orbit_size(labels) for labels, count in counts.items()):
        invalid("A nonzero simultaneous orbit is missing ordered coefficient rows")

    projected = []
    kept = defaultdict(Fraction)
    for (left, right), (a, b) in sorted(sums.items()):
        if not (a or b):
            continue
        size = orbit_size(left) * orbit_size(right)
        re, im = a / size, b / size
        kept[len(left)] += size * (re**2 + im**2)
        projected.append(dict(degree=len(left), left=left, right=right,
                              ordered_tuple_count=size, re=str(re), im=str(im)))

    def norms(total, projected_total):
        return dict(input_squared_norm=str(total), projected_squared_norm=str(projected_total),
                    removed_squared_norm=str(total - projected_total))

    return dict(kind="fock_degreewise_projection", n1=n1, n2=n2,
                normalization="Squared norm is the sum over ordered tuples of |coefficient|^2.",
                encoding="Each orbit gives the coefficient on all independent reorderings of left and right. Pair slots by k=(n2*i+n1*j) mod (n1*n2). Unlisted orbits have coefficient zero.",
                projected_orbits=projected,
                by_degree=[dict(degree=r, **norms(input_energy[r], kept[r])) for r in sorted(input_energy)],
                **norms(sum(input_energy.values()), sum(kept.values())),
                projected_tail_norm_upper_bound=None if bound is None else str(bound),
                evidence=EVIDENCE)
