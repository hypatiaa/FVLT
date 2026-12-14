"""Finite local Hermitian norm pushforwards over Z/p^d, with exact Haar scales."""

from collections import Counter
from itertools import product

from index_calculus import prime
from transfer import gaussian_scalar_reader, invalid


def integer(low, high):
    return {"type": "integer", "minimum": low, "maximum": high}


COEFFICIENT = integer(-10**9, 10**9)
RATIONAL = {"type": ["integer", "string"]}
PROPERTIES = {
    "p": integer(2, 251),
    "depth": integer(1, 8),
    "algebra": {"type": "string", "enum": ["split", "unramified", "gaussian", "quadratic_order"]},
    "trace": COEFFICIENT, "norm": COEFFICIENT,
    "diagonal": {"type": "array", "items": COEFFICIENT, "minItems": 1, "maxItems": 12},
    "upper_entries": {"type": "array", "maxItems": 66, "items": {
        "type": "array", "minItems": 4, "maxItems": 4, "items": COEFFICIENT}},
    "vector_box_mass": RATIONAL,
    "frequency_box_mass": RATIONAL,
    "test_depth": integer(0, 8),
    "boxes": {"type": "array", "maxItems": 32, "items": {
        "type": "object", "properties": {
            "centre": {"type": "array", "items": COEFFICIENT, "maxItems": 24},
            "weight": RATIONAL},
        "required": ["centre"], "additionalProperties": False}},
    "beta": COEFFICIENT,
}


def norm_polynomial(algebra, p, trace, norm):
    """Return A,B,C for Ax²+Bxy+Cy² and the generic algebra type."""
    if algebra == "quadratic_order":
        if trace is None or norm is None:
            invalid("quadratic_order requires integral trace and norm")
        discriminant = trace**2 - 4 * norm
        if not discriminant:
            invalid("The defining polynomial must be separable over Q_p")
        unit = discriminant
        valuation = 0
        while unit % p == 0:
            unit //= p
            valuation += 1
        if valuation % 2:
            kind = "ramified"
        elif p == 2:
            kind = {1: "split", 5: "unramified"}.get(unit % 8, "ramified")
        else:
            kind = "split" if pow(unit % p, (p - 1)//2, p) == 1 else "unramified"
        return (1, trace, norm), kind
    if trace is not None or norm is not None:
        invalid("trace and norm are parameters of quadratic_order")
    if algebra == "split":
        return (0, 1, 0), "split"
    if algebra == "gaussian":
        return (1, 0, 1), "ramified" if p == 2 else ("split" if p % 4 == 1 else "unramified")
    if p == 2:
        return (1, 1, 1), "unramified"
    nonsquare = next(u for u in range(2, p) if pow(u, (p-1)//2, p) == p-1)
    return (1, 0, -nonsquare), "unramified"


def coordinate_counts(modulus, p, polynomial, coefficient, centre, stride):
    A, B, C = polynomial
    counts = Counter()
    for x in range(centre[0], modulus, stride):
        for y in range(centre[1], modulus, stride):
            value = coefficient * (A*x*x + B*x*y + C*y*y)
            singular = (coefficient*(2*A*x+B*y) % p == 0 and
                        coefficient*(B*x+2*C*y) % p == 0)
            counts[value % modulus, singular] += 1
    return counts


def box_counts(modulus, p, polynomial, diagonal, centre, stride):
    counts = {(0, True): 1}
    for i, coefficient in enumerate(diagonal):
        coords = coordinate_counts(modulus, p, polynomial, coefficient,
                                   centre[2*i:2*i+2], stride)
        combined = Counter()
        for (left, ls), lc in counts.items():
            for (right, rs), rc in coords.items():
                combined[(left + right) % modulus, ls and rs] += lc * rc
        counts = combined
    return counts


def mixed_coefficients(algebra, polynomial, diagonal, upper_entries):
    """Expand z*Gz once as ordinary integral monomials without division by 2."""
    A, B, C = polynomial
    terms = []
    for i, weight in enumerate(diagonal):
        x = 2*i
        terms.extend([(x,x,A*weight), (x,x+1,B*weight), (x+1,x+1,C*weight)])
    seen = set()
    for i, j, u, v in upper_entries:
        if not 0 <= i < j < len(diagonal) or (i,j) in seen:
            invalid("upper_entries require distinct zero-based pairs i < j in range")
        seen.add((i,j))
        # Tr(conj(z_i) (u+v*w) z_j), with w²=B*w-C.
        # In the split pair basis conjugation swaps the two entries.
        if algebra == "split":
            coefficients = (0, v, u, 0)
        else:
            trace_h = 2*u+B*v
            coefficients = (trace_h, B*u+(B*B-2*C)*v, B*u+2*C*v, C*trace_h)
        for (l, r), coefficient in zip(product(range(2), repeat=2), coefficients):
            terms.append((2*i+l, 2*j+r, coefficient))
    return [(i,j,c) for i,j,c in terms if c]


def mixed_counts(modulus, p, terms, centre, stride):
    counts = Counter()
    for z in product(*(range(x, modulus, stride) for x in centre)):
        value = 0
        gradient = [0]*len(centre)
        for i,j,c in terms:
            value += c*z[i]*z[j]
            gradient[i] += c*z[j]
            gradient[j] += c*z[i]
        counts[value % modulus, all(x % p == 0 for x in gradient)] += 1
    return counts


def local_norm_fibre(p, depth, algebra="split", diagonal=None, vector_box_mass=1,
                     frequency_box_mass=1, test_depth=0, boxes=None, beta=None,
                     trace=None, norm=None, upper_entries=None):
    if not prime(p):
        invalid("p must be prime")
    modulus = p**depth
    if modulus > 256 or test_depth > depth:
        invalid("Use p^depth <= 256 and test_depth <= depth")
    diagonal = [1] if diagonal is None else diagonal
    rank = len(diagonal)
    stride = p**test_depth
    polynomial, kind = norm_polynomial(algebra, p, trace, norm)
    upper_entries = upper_entries or []
    terms = mixed_coefficients(algebra, polynomial, diagonal, upper_entries)
    scalar = gaussian_scalar_reader()
    vector_mass, frequency_mass = scalar(vector_box_mass), scalar(frequency_box_mass)
    if min(vector_mass, frequency_mass) <= 0:
        invalid("Both Haar box masses must be positive")
    if boxes is None:
        if test_depth:
            invalid("Supply boxes when test_depth is positive")
        boxes = [{"centre": [0]*(2*rank)}]
    side = modulus//stride
    if upper_entries:
        work = len(boxes)*side**(2*rank)*(len(terms)+2*rank)
    else:
        work = len(boxes)*(rank*side**2 + (rank-1)*4*modulus**2)
    if work > 6_000_000:
        invalid("Work limit exceeded; reduce depth, rank, or box count, or restrict the box")
    seen = set()
    occupied = Counter()
    weighted = Counter()
    for box in boxes:
        centre = box.get("centre")
        if (set(box) - {"centre", "weight"} or not isinstance(centre, list) or
                len(centre) != 2*rank or any(type(x) is not int or abs(x)>10**9 for x in centre)):
            invalid("Each box needs one integral coordinate pair per diagonal entry")
        centre = tuple(x % stride for x in centre)
        if centre in seen:
            invalid("Two boxes coincide at test_depth")
        seen.add(centre)
        weight = scalar(box.get("weight", 1))
        if not weight:
            continue
        if upper_entries:
            counts = mixed_counts(modulus, p, terms, centre, stride)
        else:
            counts = box_counts(modulus, p, polynomial, diagonal, centre, stride)
        for key, count in counts.items():
            occupied[key] += count
            weighted[key] += weight*count

    cell = vector_mass / modulus**(2*rank)
    levels = []
    for k in range(1, depth+1):
        m = p**k
        residue_counts, masses = Counter(), Counter()
        for (b, singular), count in occupied.items():
            key = (b % m, singular)
            residue_counts[key] += count
            masses[key] += weighted[b, singular]*cell
        targets = [beta % m] if beta is not None else sorted({b for b, _ in residue_counts})
        rows = []
        for b in targets:
            regular, singular = masses[b, False], masses[b, True]
            mass = regular + singular
            rows.append({"residue": b, "parent": b % (m//p) if k > 1 else None,
                         "regular_cells": residue_counts[b, False],
                         "singular_cells": residue_counts[b, True],
                         "regular_mass": str(regular), "singular_mass": str(singular),
                         "mass": str(mass), "density": str(mass*m*frequency_mass)})
        levels.append({"depth": k, "modulus": m,
                       "dual_frequency_cutoff_mass": str(m*frequency_mass),
                       "value_cylinder_mass": str(1/(m*frequency_mass)), "fibres": rows})
    return {"base": "Z_p", "p": p, "algebra": algebra, "generic_split_type": kind,
            "norm_coefficients_x2_xy_y2": list(polynomial), "diagonal": diagonal,
            "upper_entries": upper_entries, "coordinate_order": "x0,y0,x1,y1,...",
            "test_depth": test_depth, "vector_box_mass": str(vector_mass),
            "frequency_box_mass": str(frequency_mass), "additive_character_conductor": "Z_p",
            "finest_modulus": modulus, "vector_cell_mass": str(cell),
            "test_integral": str(sum(weighted.values())*cell), "levels": levels}
