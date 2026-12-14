"""Exact subgroup volumes for the standard upper flag in GL_r(Q_p)."""
from fractions import Fraction
from math import isqrt, prod

from transfer import invalid


def split_cartan_report(p, exponents, depth):
    """Normalize K=GL_r(Z_p) to mass one; depths count powers of p."""
    if type(p) is not int or not 2 <= p <= 1_000_003 or any(
        p % d == 0 for d in range(2, isqrt(p) + 1)
    ):
        invalid("p must be prime and at most 1000003")
    if type(depth) is not int or not 1 <= depth <= 32:
        invalid("depth must be an integer from 1 through 32")
    if not isinstance(exponents, (tuple, list)) or not 1 <= len(exponents) <= 32:
        invalid("supply between 1 and 32 Cartan exponents")
    if any(type(e) is not int or abs(e) > 4096 for e in exponents):
        invalid("Cartan exponents must be integers of absolute value at most 4096")
    if list(exponents) != sorted(exponents, reverse=True):
        invalid("Cartan exponents must be in nonincreasing order")

    rank = len(exponents)
    length = sum(e - f for i, e in enumerate(exponents) for f in exponents[i+1:])
    # Keep decimal output portable even on interpreters with an integer-string limit.
    if (rank * rank * depth + length) * p.bit_length() > 12_000:
        invalid("result exceeds the exact integer output budget; reduce depth, rank, or spread")
    gl = prod(p**rank - p**j for j in range(rank))
    unipotent = p ** (rank * (rank - 1) // 2)
    borel = (p - 1)**rank * unipotent
    lifts = p ** (rank * rank * (depth - 1))
    iwahori_volume = Fraction(borel, gl)
    pro_iwahori_volume = Fraction(unipotent, gl)
    translation_index = p**length

    roots = []
    for a, e in enumerate(exponents):
        for b, f in enumerate(exponents):
            if a == b:
                continue
            delta = e - f
            # I has parameter p^base Z_p in the (a,b) root group. Conjugation
            # shifts that threshold by delta. Intersect before reducing mod p^depth.
            base = int(a > b)
            threshold = base + max(0, delta)
            roots.append({
                "a": a, "b": b, "valuation_shift": delta,
                "iwahori_min_valuation": base,
                "intersection_min_valuation": threshold,
                "intersection_residues_mod_p_depth": p**max(0, depth - threshold),
                "additive_scale_factor": str(Fraction(p) ** (-delta)),
            })
    return {
        "mode": "split_gl", "p": p, "depth": depth, "rank": rank,
        "exponents": list(exponents), "model": "GL_r(Q_p), standard upper flag",
        "normalization": "vol(GL_r(Z_p)) = 1; additive vol(Z_p) = 1",
        "quotient_counts": {
            "compact_group": gl * lifts, "iwahori": borel * lifts,
            "pro_unipotent_iwahori": unipotent * lifts,
        },
        "volumes": {
            "iwahori": str(iwahori_volume),
            "pro_unipotent_iwahori": str(pro_iwahori_volume),
            "principal_congruence_kernel": str(Fraction(1, gl * lifts)),
            "iwahori_intersect_cartan_conjugate": str(iwahori_volume / translation_index),
            "iwahori_cartan_double_coset": str(iwahori_volume * translation_index),
        },
        "translation_length": length, "iwahori_double_coset_right_cosets": translation_index,
        "root_spaces": roots,
        "standing": "Exact split GL subgroup and double-coset volumes with the stated Haar normalization.",
    }
