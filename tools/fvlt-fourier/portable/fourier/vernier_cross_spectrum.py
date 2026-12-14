"""Exact block cross-spectrum of the 72 Vernier quotient cells."""
from fractions import Fraction
from functools import lru_cache
from copy import deepcopy
from hashlib import sha256
from math import isqrt

import numpy as np

from engine import ToolError, _json_exact_int, _require_int, arithmetic_sieve, ramanujan_spectrum

PERIOD = 72
MAX_X = 1_000_000_000
MAX_PAGE = 64
CONDUCTORS = tuple(q for q in range(1, PERIOD + 1) if PERIOD % q == 0)
POLICIES = ("mobius", "all_positive", "shuffled", "chi4_twist")
PROPERTIES = {
    "x": {"type": "integer", "minimum": 12, "maximum": MAX_X},
    "w": {"type": "integer", "minimum": 1, "maximum": MAX_X},
    "coefficient_policy": {"type": "string", "enum": list(POLICIES), "default": "mobius"},
    "seed": {"type": "integer", "minimum": 0, "maximum": 2**32 - 1,
             "description": "SHA-256 sign permutation seed for the shuffled policy."},
    "detail": {"type": "string", "enum": ["summary", "blocks", "rows"], "default": "summary"},
    "offset": {"type": "integer", "minimum": 0, "default": 0,
               "description": "Zero-based start of the block or row page."},
    "limit": {"type": "integer", "minimum": 1, "maximum": MAX_PAGE, "default": 16},
}


def _band_count(n):
    def coprime_six(t):
        return (t + 5) // 6 + (t + 1) // 6

    return coprime_six(n) - coprime_six(n // 2)


def _require_identity(ok, identity):
    if not ok:
        raise ToolError("EXACT_CHECK_FAILED", identity)


def _ratio(value, denominator=PERIOD):
    return str(Fraction(int(value), denominator))


def _vector(values):
    return [_ratio(value) for value in values]


@lru_cache(maxsize=1)
def _kernels():
    i = np.arange(PERIOD, dtype=np.int64)
    base = _band_count(i // 6)
    k2 = _band_count(i // 3) - 2 * base
    k3 = _band_count(i // 2) - 3 * base
    mu = arithmetic_sieve(PERIOD)[1]
    k2_k3 = np.stack((k2, k3, k2 + k3))
    projectors = []
    difference = i[:, None] - i[None, :]
    for q in CONDUCTORS:
        ramanujan = sum(j * mu[q // j] * (difference % j == 0)
                       for j in CONDUCTORS if q % j == 0)
        projectors.append(ramanujan)
    # Each projected cell is its integer numerator divided by 72.
    numerators = (k2_k3 @ np.stack(projectors)).transpose(1, 0, 2)
    _require_identity(np.array_equal(numerators.sum(axis=1), PERIOD * k2_k3),
                      "Conductor projections did not reconstruct the kernels.")
    readings = {}
    for name, vector, projection in zip(("K2", "K3", "K"), k2_k3, numerators):
        spectrum = ramanujan_spectrum(PERIOD, signal_values=vector.tolist(), compute_cuts=False)
        inner_products = projection @ projection.T
        _require_identity(np.array_equal(inner_products, np.diag(np.diag(inner_products))),
                          "Exact conductors were not orthogonal on the complete cell space.")
        full = sum(int(v) for v in vector**2)
        for index, channel in enumerate(spectrum["channels"]):
            _require_identity(channel["q"] == CONDUCTORS[index] and
                              Fraction(int(inner_products[index, index]), PERIOD**2)
                              == Fraction(channel["E_q_full_exact"]),
                              "Projection energy disagreed with RamanujanSpectrum.")
        line = Fraction(spectrum["energy_summary"]["sum_E_q_line_exact"])
        readings[name] = {
            "cells": vector.tolist(),
            "projected_cells_by_conductor": [_vector(row) for row in projection],
            "full_energy_by_conductor": [_ratio(v, PERIOD**2) for v in np.diag(inner_products)],
            "full_energy": str(full),
            "line_energy": str(line),
            "energy_outside_lines": str(full - line),
        }
    return k2_k3, numerators, readings


def _coefficients(h, policy, seed):
    result = np.array(arithmetic_sieve(h)[1], dtype=np.int64)
    result[::2] = 0
    result[::3] = 0
    support = np.flatnonzero(result)
    if policy == "all_positive":
        result[support] = 1
    elif policy == "chi4_twist":
        result[support[support % 4 == 3]] *= -1
    elif policy == "shuffled":
        order = sorted(support.tolist(), key=lambda n: (sha256(f"{seed}:{n}".encode("ascii")).digest(), n))
        result[support] = result[order]
    return result


def _row_counts(x, h, d, positive_prefix, negative_prefix):
    """Count positive and negative upper factors in each quotient cell."""
    lo = max(d, h // d)
    counts = np.zeros((2, PERIOD), dtype=np.int64)
    if lo < h:
        v = 6 * x // d
        q = np.arange(v // h, v // (lo + 1) + 1, dtype=np.int64)
        right = np.minimum(h, v // q)
        left = np.maximum(lo, v // (q + 1))
        # For skipped quotient values right == left, so their count is zero.
        cells = q % PERIOD
        np.add.at(counts[0], cells, positive_prefix[right] - positive_prefix[left])
        np.add.at(counts[1], cells, negative_prefix[right] - negative_prefix[left])
    return counts


def vernier_cross_spectrum(x, w, coefficient_policy="mobius", seed=None, detail="summary", offset=0, limit=16):
    """Measure exact conductor interference after folding signed factor pairs into row blocks."""
    x = _require_int(x, "x", 12, MAX_X)
    w = _require_int(w, "w", 1, MAX_X)
    offset = _require_int(offset, "offset", 0, MAX_X)
    limit = _require_int(limit, "limit", 1, MAX_PAGE)
    if coefficient_policy not in POLICIES or detail not in ("summary", "blocks", "rows"):
        raise ToolError("INVALID_ARGUMENT", "Unknown coefficient policy or detail level.")
    if seed is not None and coefficient_policy != "shuffled":
        raise ToolError("INVALID_ARGUMENT", "seed applies only to the shuffled coefficient policy.")
    if coefficient_policy == "shuffled":
        seed = _require_int(0 if seed is None else seed, "seed", 0, 2**32 - 1)

    h = isqrt(3 * x)
    kernels, projection, kernel_readings = _kernels()
    a = _coefficients(h, coefficient_policy, seed)
    positive, negative = (np.cumsum(a == sign, dtype=np.int64) for sign in (1, -1))
    # With x <= 10^9 these accumulators fit in int64. The squared block products
    # below use Python integers so even highly biased controls cannot overflow.
    populations = np.zeros((2, PERIOD), dtype=np.int64)
    fields = np.zeros((h + 1, 3, len(CONDUCTORS)), dtype=np.int64)
    raw_rows = np.zeros((h, 3), dtype=np.int64)
    detail_rows = []
    for d in range(1, h + 1):
        counts = _row_counts(x, h, d, positive, negative)
        signed = counts[0] - counts[1]
        fields[d] = projection @ signed
        if a[d]:
            populations += counts if a[d] == 1 else counts[::-1]
            raw_rows[d - 1] = a[d] * (kernels @ signed)
        if detail == "rows" and offset < d <= offset + limit:
            detail_rows.append((a[d] * signed).tolist())

    G = a[1:, None, None] * fields[1:]
    _require_identity(np.array_equal(G.sum(axis=2), PERIOD * raw_rows),
                      "Conductor and cell sums differed on at least one row.")
    block_starts = np.arange(0, h, w)
    blocks = np.add.reduceat(G, block_starts, axis=0)
    scalar_blocks = np.add.reduceat(raw_rows, block_starts, axis=0)
    totals = raw_rows.sum(axis=0)
    signed_population = populations[0] - populations[1]
    _require_identity(np.array_equal(kernels @ signed_population, totals),
                      "Cell populations did not reconstruct the total row sum.")

    vectors = blocks[:, 2, :].tolist()
    columns = list(zip(*vectors))
    cross = [[sum(left * right for left, right in zip(column, other))
              for other in columns] for column in columns]
    R = sum(value**2 for value in scalar_blocks[:, 2].tolist())
    trace = sum(cross[i][i] for i in range(len(CONDUCTORS)))
    interference = sum(2 * cross[i][j] for i in range(len(CONDUCTORS))
                       for j in range(i + 1, len(CONDUCTORS)))
    _require_identity(trace + interference == PERIOD**2 * R,
                      "The trace plus twice the off-diagonal sum did not reconstruct R_w.")

    # Boundary potentials use the unweighted fields, including rows with a(d)=0.
    # The phase kernel is zero outside the active product region, even when its
    # projection at residue zero would be nonzero inside that region.
    tails = positive[-1] - negative[-1] - (positive - negative)
    diagonal = np.zeros((h + 1, len(CONDUCTORS)), dtype=np.int64)
    d = np.arange(1, h + 1, dtype=np.int64)
    active = d[d**2 > h]
    diagonal[active] = projection[2][:, (6 * x // active**2) % PERIOD].T
    field = fields[:, 2, :]
    potential = 2 * tails[:, None] * field - diagonal * tails[:, None]**2
    corrections = diagonal[1:] * a[1:, None]**2
    jumps = (2 * tails[:-1, None] * (field[:-1] - field[1:] - diagonal[1:] * a[1:, None])
             - (diagonal[:-1] - diagonal[1:]) * tails[:-1, None]**2)
    _require_identity(np.array_equal(2 * G[:, 2, :], potential[:-1] - potential[1:] - corrections - jumps),
                      "Signed boundary identity failed on at least one row.")

    details = []
    if detail != "summary":
        count = h if detail == "rows" else len(block_starts)
        for index in range(offset, min(count, offset + limit)):
            if detail == "rows":
                lo, end = index, index + 1
                values = G[index]
            else:
                lo, end = index * w, min(h, (index + 1) * w)
                values = blocks[index]
            item = {
                "interval": [lo + 1, end],
                "G": _vector(values[2]),
                "G_K2": _vector(values[0]),
                "G_K3": _vector(values[1]),
                "H": _vector(jumps[lo:end].sum(axis=0)),
                "Z": _vector(corrections[lo:end].sum(axis=0)),
                "P_left_minus_right": _vector(potential[lo] - potential[end]),
            }
            if detail == "rows":
                item["signed_cell_populations"] = detail_rows[index - offset]
            details.append(item)
        page_end = offset + len(details)
        page = {"kind": detail, "count": count, "offset": offset,
                "next_offset": page_end if page_end < count else None, "items": details}
    else:
        page = None

    return {
        "tool": "vernier_cross_spectrum",
        "scope": "Exact finite computation on the specified off-diagonal pair range. The uniform estimate is open.",
        "inputs": {"x": x, "h": h, "w": w, "coefficient_policy": coefficient_policy, "seed": seed},
        "conductors": list(CONDUCTORS),
        "kernels": deepcopy(kernel_readings),
        "cell_populations": {"positive": populations[0].tolist(), "negative": populations[1].tolist(),
                             "signed": signed_population.tolist()},
        "sum_G": _json_exact_int(int(totals[2])),
        "sum_G_K2": _json_exact_int(int(totals[0])),
        "sum_G_K3": _json_exact_int(int(totals[1])),
        "sum_G_by_conductor": _vector(G[:, 2, :].sum(axis=0)),
        "block_count": len(vectors),
        "R_w": _json_exact_int(R),
        "C": [[_ratio(v, PERIOD**2) for v in row] for row in cross],
        "trace_C": _ratio(trace, PERIOD**2),
        "twice_off_diagonal_C": _ratio(interference, PERIOD**2),
        "twice_C_36_72": _ratio(2 * cross[CONDUCTORS.index(36)][CONDUCTORS.index(72)], PERIOD**2),
        "boundary_by_conductor": {
            "H_sum": _vector(jumps.sum(axis=0)), "Z_sum": _vector(corrections.sum(axis=0)),
            "P_0_minus_P_h": _vector(potential[0] - potential[h]),
        },
        "checks": {
            "complete_kernel_orthogonality": True,
            "ramanujan_spectrum_energy_agreement": True,
            "row_and_cell_reconstruction": True,
            "signed_boundary_identity_each_row": True,
            "cross_matrix_conservation": True,
        },
        "detail": page,
    }
