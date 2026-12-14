"""Ambient charge-one modes on sparse rational polynomials in the oscillator labels."""
from fractions import Fraction
from math import gcd

from transfer import gaussian_scalar_reader, invalid


MODE_LIMIT = 32
TERM_LIMIT = 16
DEGREE_LIMIT = 12
LABEL_LIMIT = 10**6
OUTPUT_LIMIT = 512
STATE_SCHEMA = {
    "type": "array", "maxItems": TERM_LIMIT,
    "description": "Sparse polynomial terms. Repeated labels are powers; empty labels denote 1.",
    "items": {
        "type": "object", "required": ["coefficient", "labels"], "additionalProperties": False,
        "properties": {
            "coefficient": {"type": ["integer", "string"], "description": "Exact integer or rational p/q."},
            "labels": {"type": "array", "maxItems": DEGREE_LIMIT,
                       "items": {"type": "integer", "minimum": 0, "maximum": LABEL_LIMIT}},
        },
    },
}


def accumulate(poly, key, value):
    total = poly.get(key, 0) + value
    if total:
        poly[key] = total
    else:
        poly.pop(key, None)


def read_state(terms):
    if not isinstance(terms, list) or len(terms) > TERM_LIMIT:
        invalid(f"state must contain at most {TERM_LIMIT} terms")
    scalar = gaussian_scalar_reader()
    poly = {}
    for term in terms:
        if not isinstance(term, dict) or set(term) != {"coefficient", "labels"}:
            invalid("Each state term needs coefficient and labels")
        labels = term["labels"]
        if (not isinstance(labels, list) or len(labels) > DEGREE_LIMIT or
                any(type(k) is not int or not 0 <= k <= LABEL_LIMIT for k in labels)):
            invalid(f"Use up to {DEGREE_LIMIT} labels in 0..{LABEL_LIMIT} per input term")
        accumulate(poly, tuple(sorted(labels)), scalar(term["coefficient"]))
    return poly


def apply_mode(index, poly):
    result = {}
    for labels, coeff in poly.items():
        if index == 0:
            accumulate(result, labels, coeff * sum(labels))
            continue
        # A derivative can only hit an occupied label. Iterating occurrences
        # supplies its multiplicity, including when several labels coincide.
        for i, k in enumerate(labels):
            shifted = k - index
            if k and shifted > 0:
                new_labels = labels[:i] + labels[i+1:] + (shifted,)
                accumulate(result, tuple(sorted(new_labels)), coeff * k)
            if index > 0 and 0 < k < index:
                # One unordered pair of occurrences accounts for both orders
                # in the half-weighted second derivative.
                for j in range(i + 1, len(labels)):
                    if k + labels[j] == index:
                        remaining = labels[:i] + labels[i+1:j] + labels[j+1:]
                        accumulate(result, remaining, coeff * k * labels[j])
        if index < 0:
            for k in range(1, (-index) // 2 + 1):
                partner = -index - k
                weight = coeff / 2 if k == partner else coeff
                accumulate(result, tuple(sorted((*labels, k, partner))), weight)
    return result


def combine(left, left_scale, right, right_scale):
    result = {}
    for poly, scale in ((left, left_scale), (right, right_scale)):
        for labels, coeff in poly.items():
            accumulate(result, labels, scale * coeff)
    return result


def encode(poly):
    if len(poly) > OUTPUT_LIMIT:
        invalid(f"A polynomial in the returned trace exceeds {OUTPUT_LIMIT} terms; use a smaller example")
    return [{"coefficient": str(coeff), "labels": list(labels)} for labels, coeff in sorted(poly.items())]


def conductor_readout(poly, N):
    bins = {}
    for labels, coeff in poly.items():
        if len(labels) == 1 and gcd(labels[0], N) == 1:
            accumulate(bins, labels[0] % N, coeff)
    return [{"bin": k, "coefficient": str(coeff)} for k, coeff in sorted(bins.items())]


def polynomial_commutator(N, m, n, terms):
    if any(type(k) is not int or abs(k) > MODE_LIMIT for k in (m, n)):
        invalid(f"polynomial mode indices m,n must be integers in {-MODE_LIMIT}..{MODE_LIMIT}")
    v = read_state(terms)
    mn = apply_mode(m, apply_mode(n, v))
    nm = apply_mode(n, apply_mode(m, v))
    bracket = combine(mn, 1, nm, -1)
    central = Fraction(m**3 - m, 12) if m + n == 0 else Fraction(0)
    rhs = combine(apply_mode(m+n, v), m-n, v, central)
    return {"m": m, "n": n, "state": encode(v),
            "L_m_after_L_n": encode(mn), "L_n_after_L_m": encode(nm),
            "commutator": encode(bracket), "central_coefficient": str(central),
            "virasoro_rhs": encode(rhs), "agrees": bracket == rhs,
            "output_readout": conductor_readout(bracket, N),
            "theorem": "FVLT.VacuumOperators.polynomial_virasoro_bracket"}
