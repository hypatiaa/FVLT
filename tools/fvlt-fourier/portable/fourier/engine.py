"""FVLT Fourier v0.2.1 — Core exact mathematical engine.

Headless computational workbench mirroring the FVLT / Fourier viewers:
  1. fourier_comb              (FourierHelix.lean, II.5, II.23.9, FF-3)
  2. farey_ford_orbit          (FF-3 Ford circles, Stern-Brocot, SL(2,Z) pen)
  3. ramanujan_spectrum        (Rmk II.3a/II.3b, Thm II.3c, exact Q-ranks & S_u)
  4. divisor_cat0              (CAT(0) box X(N), CAT(1) Lk(d), Gromov flag, W(X(N)))
  5. kashiwara_crystal         (Rmk 9.7j Reading 1 & Rmk 9.7j.1 Reading 2 SCD)
  6. factor_oracle_walk        (FactorSearch.lean, FactorPath.lean, ALG-1/2/3/5)
  7. arithmetic_fourier_energy (ARITHMETIC_FOURIER_LEAN exact rational ||D_{X,B}||_nu^2)

Pure read-only computation. Every function enforces explicit finite domain bounds
and returns deterministic JSON-serializable dicts with exact integer / Fraction
strings alongside float display annotations.
"""

from __future__ import annotations

import cmath
import itertools
import math
from decimal import Decimal
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

# ---------------------------------------------------------------------------
# Guardrails & exact arithmetic primitives
# ---------------------------------------------------------------------------

MAX_ORACLE_N = 10**12
MAX_SPECTRUM_N = 1_000_000
MAX_SPECTRUM_L = 1_000_000
MAX_DIVISOR_TAU = 4096
MAX_CRYSTAL_TAU = 2048
MAX_FAREY_ORDER = 100
MAX_ENERGY_X = 25_000
MAX_COMB_M = 256


class ToolError(ValueError):
    """Structured user/domain error returned cleanly by MCP and CLI."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.message = message


def _require_int(val: Any, name: str, lo: Optional[int] = None, hi: Optional[int] = None) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ToolError("INVALID_ARGUMENT", f"{name} must be an integer")
    if lo is not None and val < lo:
        raise ToolError("OUT_OF_RANGE", f"{name} must be >= {lo}")
    if hi is not None and val > hi:
        raise ToolError("OUT_OF_RANGE", f"{name} must be <= {hi}")
    return val


def _parse_fraction(val: Any, name: str) -> Fraction:
    if isinstance(val, bool):
        raise ToolError("INVALID_ARGUMENT", f"{name} must be an integer, rational string, or number")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise ToolError("INVALID_ARGUMENT", f"{name} cannot be empty")
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise ToolError("INVALID_ARGUMENT", f"Cannot parse {name}={val!r} as exact rational") from exc
    if isinstance(val, Decimal):
        if not val.is_finite():
            raise ToolError("INVALID_ARGUMENT", f"{name} must be finite")
        return Fraction(val)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ToolError("INVALID_ARGUMENT", f"{name} must be finite")
        # A direct float caller supplies a decimal to the precision that repr preserves.
        return Fraction(str(val))
    raise ToolError("INVALID_ARGUMENT", f"{name} must be int, rational string, or finite number")


def _int_decimal(value: int) -> str:
    """Render an exact integer using bounded decimal conversions."""
    if value.bit_length() <= 1024:
        return str(value)
    sign = "-" if value < 0 else ""
    value = abs(value)
    chunks = []
    while value >= 10**9:
        value, remainder = divmod(value, 10**9)
        chunks.append(f"{remainder:09d}")
    return sign + str(value) + "".join(reversed(chunks))


def _json_exact_int(value: int) -> int | str:
    # Keep JSON integer fields unless Python's decimal digit limit prevents serialization.
    try:
        str(value)
    except ValueError:
        return _int_decimal(value)
    return value


def _frac_str(q: Fraction) -> str:
    numerator = _int_decimal(q.numerator)
    if q.denominator == 1:
        return numerator
    return numerator + "/" + _int_decimal(q.denominator)


def factorize(n: int) -> List[Tuple[int, int]]:
    """Exact prime factorization [(p_1, a_1), ...] in ascending prime order."""
    if n < 1:
        raise ToolError("OUT_OF_RANGE", "n must be >= 1")
    out: List[Tuple[int, int]] = []
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            a = 0
            while x % d == 0:
                x //= d
                a += 1
            out.append((d, a))
        d = 3 if d == 2 else d + 2
    if x > 1:
        out.append((x, 1))
    return out


def divisors_from_factors(facs: Sequence[Tuple[int, int]]) -> List[int]:
    divs = [1]
    for p, a in facs:
        cur = []
        pe = 1
        for _ in range(a + 1):
            for d in divs:
                cur.append(d * pe)
            pe *= p
        divs = cur
    divs.sort()
    return divs


def totient_prime_power(p: int, e: int) -> int:
    return 1 if e == 0 else (p - 1) * (p ** (e - 1))


def totient_from_factors(facs: Sequence[Tuple[int, int]]) -> int:
    return math.prod(totient_prime_power(p, a) for p, a in facs)


def ramanujan_prime_power(p: int, a: int) -> np.ndarray:
    C = np.zeros((a + 1, a + 1), dtype=np.int64)
    for r in range(a + 1):
        for e in range(a + 1):
            if r == 0:
                C[r, e] = 1
            elif e >= r:
                C[r, e] = (p - 1) * (p ** (r - 1))
            elif e == r - 1:
                C[r, e] = -(p ** (r - 1))
            else:
                C[r, e] = 0
    return C


def local_unitary_bridge(p: int, a: int) -> np.ndarray:
    C = ramanujan_prime_power(p, a).astype(np.float64)
    U = np.zeros_like(C)
    pa = float(p ** a)
    for r in range(a + 1):
        phi_pr = float(totient_prime_power(p, r))
        for e in range(a + 1):
            phi_rem = float(totient_prime_power(p, a - e))
            U[r, e] = math.sqrt(phi_rem / (pa * phi_pr)) * C[r, e]
    return U


def exact_rank_int(mat: Sequence[Sequence[int]]) -> int:
    rows = [[Fraction(int(x)) for x in row] for row in mat]
    if not rows or not rows[0]:
        return 0
    m, n = len(rows), len(rows[0])
    if m > n:
        rows = [[rows[i][j] for i in range(m)] for j in range(n)]
        m, n = n, m
    r = 0
    for col in range(n):
        pivot = None
        for i in range(r, m):
            if rows[i][col] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        pv = rows[r][col]
        if pv != 1:
            for j in range(col, n):
                rows[r][j] /= pv
        for i in range(r + 1, m):
            f = rows[i][col]
            if f != 0:
                for j in range(col, n):
                    rows[i][j] -= f * rows[r][j]
        r += 1
        if r == m:
            break
    return r


def schmidt_entropy(mat: np.ndarray) -> float:
    s = np.linalg.svd(mat.astype(np.float64), compute_uv=False)
    energy = float(np.sum(s * s))
    if energy == 0.0:
        return 0.0
    p = (s * s) / energy
    ent = -float(sum(pi * math.log2(pi) for pi in p if pi > 1e-30))
    return 0.0 if abs(ent) < 1e-15 else ent


def arithmetic_sieve(limit: int) -> Tuple[List[bool], List[int], List[int], List[int]]:
    is_p = [False, False] + [True] * max(0, limit - 1)
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    phi = list(range(limit + 1))
    mu[1] = 1
    lam[1] = 1
    primes: List[int] = []
    for i in range(2, limit + 1):
        if is_p[i]:
            primes.append(i)
            mu[i] = -1
            lam[i] = -1
            phi[i] = i - 1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            is_p[ip] = False
            lam[ip] = -lam[i]
            if i % p == 0:
                mu[ip] = 0
                phi[ip] = phi[i] * p
                break
            mu[ip] = -mu[i]
            phi[ip] = phi[i] * (p - 1)
    return is_p, mu, lam, phi


def _c_dict(z: complex) -> Dict[str, float]:
    re = 0.0 if abs(z.real) < 1e-14 else round(z.real, 12)
    im = 0.0 if abs(z.imag) < 1e-14 else round(z.imag, 12)
    return {"re": re, "im": im, "abs": round(abs(z), 12)}


# ---------------------------------------------------------------------------
# Tool 1: fourier_comb
# ---------------------------------------------------------------------------

def _comb_finite(value: float, field: str) -> float:
    if not math.isfinite(value):
        raise ToolError("OUT_OF_RANGE", f"FourierComb {field} exceeds the binary64 display range")
    return value


def _comb_display_input(value: Any, name: str) -> float:
    try:
        converted = float(value)
    except OverflowError as exc:
        raise ToolError("OUT_OF_RANGE", f"FourierComb {name} exceeds the binary64 display range") from exc
    except (TypeError, ValueError) as exc:
        raise ToolError("INVALID_ARGUMENT", f"{name} must be a finite number") from exc
    if not math.isfinite(converted) and (not isinstance(value, Decimal) or not value.is_finite()):
        raise ToolError("INVALID_ARGUMENT", f"{name} must be a finite number")
    return _comb_finite(converted, name)


def _comb_radius(N: int, alpha: float, n6: Any, n6_float: float) -> float:
    if n6 == 0 or N == 1 or alpha == 0:
        return abs(n6_float)
    try:
        power = float(N) ** alpha
    except OverflowError:
        power = math.inf
    min_normal = float.fromhex("0x1.0p-1022")
    if abs(n6_float) >= min_normal and min_normal <= power < math.inf:
        return _comb_finite(abs(n6_float) * power, "radius")

    # Evaluate the product in log space when one factor rounds to a
    # subnormal, zero, or infinity on its own.
    if isinstance(n6, Decimal):
        log_multiplier = float(n6.copy_abs().ln())
    elif isinstance(n6, Fraction):
        log_multiplier = math.log(abs(n6.numerator)) - math.log(n6.denominator)
    else:
        log_multiplier = math.log(abs(n6_float))
    try:
        radius = math.exp(log_multiplier + alpha * math.log(N))
    except OverflowError as exc:
        raise ToolError("OUT_OF_RANGE", "FourierComb radius exceeds the binary64 display range") from exc
    return _comb_finite(radius, "radius")


def _comb_phasor(half_turns: Fraction) -> complex:
    # Reduce about the nearest axis before conversion. In particular, exact
    # axis angles should not acquire a transverse component at large radii.
    quadrant, offset = divmod(2 * half_turns + Fraction(1, 2), 1)
    angle = (math.pi / 2) * float(offset - Fraction(1, 2))
    return (1, 1j, -1, -1j)[quadrant % 4] * cmath.exp(1j * angle)


def _comb_magnitude(z: complex, field: str) -> float:
    try:
        return _comb_finite(abs(z), field)
    except OverflowError as exc:
        raise ToolError("OUT_OF_RANGE", f"FourierComb {field} exceeds the binary64 display range") from exc


def _comb_point(z: complex, field: str) -> Dict[str, float]:
    _comb_magnitude(z, field)
    return _c_dict(z)


def fourier_comb(
    N: int,
    s: Any = 1,
    t1: int = 1,
    t2: int = 1,
    m: int = 2,
    alpha: float = 0.0,
    n6: float = 1.0,
) -> Dict[str, Any]:
    """Centered m-comb / Vernier gearbox, Clifford lift, and FF-3 Ford address."""
    N = _require_int(N, "N", 1, MAX_ORACLE_N)
    t1 = _require_int(t1, "t1", -10**9, 10**9)
    t2 = _require_int(t2, "t2", -10**9, 10**9)
    m = _require_int(m, "m", 1, MAX_COMB_M)
    s_q = _parse_fraction(s, "s")
    alpha_f = _comb_display_input(alpha, "alpha")
    n6_f = _comb_display_input(n6, "n6")

    # Exact offsets(m, j) per FourierHelix.lean
    if m % 2 == 1:
        offsets = [j - (m // 2) for j in range(m)]
        stride = 1
    else:
        offsets = [2 * j - m + 1 for j in range(m)]
        stride = 2

    # Exact rational carrier A/pi = t1*s and spread x = t2*s/N
    carrier_pi = Fraction(t1, 1) * s_q
    x_ford = Fraction(t2, N) * s_q  # FF-3 Ford address
    phase_addr_z1 = carrier_pi - x_ford  # k1*s/N when c=-1 (t1*s - t2*s/N)

    # The float radius is for display. Its exact zero and sign follow the multiplier.
    n6_sign = n6 if isinstance(n6, (Decimal, Fraction)) else n6_f
    radius_is_zero = n6_sign == 0
    y_reflected = n6_sign < 0
    phase_z1_effective = 1 - phase_addr_z1 if y_reflected else phase_addr_z1
    rho_mag = _comb_radius(N, alpha_f, n6_sign, n6_f)

    # Exact alignment / closure predicates from FourierHelix.lean:
    # q = exp(i * pi * stride * x_ford). Aligned iff q = 1 iff (stride * x_ford) is an even integer.
    # For odd m (stride=1): x_ford in 2Z; for even m (stride=2): x_ford in Z.
    q_half_turns = Fraction(stride, 1) * x_ford
    aligned = (q_half_turns.denominator == 1) and (q_half_turns.numerator % 2 == 0)
    # Full comb closes (walk(m) == 0 for rho != 0 and not aligned) iff q^m == 1 iff (m * stride * x_ford) in 2Z
    full_half_turns = Fraction(m * stride, 1) * x_ford
    full_closes = radius_is_zero or (
        (not aligned) and (full_half_turns.denominator == 1) and (full_half_turns.numerator % 2 == 0)
    )

    # Build teeth, gearbox labels k_c = N*t1 + c*t2, and ordered prefix walk
    teeth = []
    walk_pts = [_c_dict(0j)]
    acc = 0j
    for j, c in enumerate(offsets):
        k_c = N * t1 + c * t2
        half_turns = Fraction(k_c, N) * s_q
        # v3.3.1: positive reference z = rho_mag * exp(i*pi*half_turns); n6 < 0 sends z -> -conj(z)
        z = rho_mag * _comb_phasor(half_turns)
        if y_reflected:
            z = -z.conjugate()
            eff_half_turns = Fraction(1, 1) - half_turns
        else:
            eff_half_turns = half_turns
        acc += z
        # Reduced winding on Clifford torus flow (p, q)_c = (N*t1, -c*t2), Lemma II.23.9a
        p_flow = N * t1
        q_flow = -c * t2
        cov_mult = math.gcd(abs(p_flow), abs(q_flow)) if (p_flow != 0 or q_flow != 0) else 0
        teeth.append(
            {
                "index": j,
                "offset_c": c,
                "gearbox_k_c": k_c,
                "clifford_flow_pq": [p_flow, q_flow],
                "covering_multiplicity": cov_mult,
                "phase_half_turns_exact": _frac_str(eff_half_turns),
                "on_real_axis": radius_is_zero or eff_half_turns.denominator == 1,
                "z": _comb_point(z, "tooth"),
            }
        )
        walk_pts.append(_comb_point(acc, "walk vertex"))

    # Closed-form check from FourierHelix.lean: full_comb = rho * u * sum_c cos(pi * c * x)
    # (for positive reference n6 >= 0; y-reflection applies z -> -conj(z) to the whole walk)
    u_ref = _comb_phasor(carrier_pi)
    cos_sum = sum(_comb_phasor(c * x_ford).real for c in offsets)
    closed_form_endpoint = rho_mag * u_ref * cos_sum
    if y_reflected:
        closed_form_endpoint = -closed_form_endpoint.conjugate()

    # FF-3 Ford circle at x_ford = p/q
    ford_radius = Fraction(1, 2 * x_ford.denominator * x_ford.denominator)
    pair_diff = None
    if m == 2:
        # C = z1 - z2 = -2 i rho u sin(pi x) in positive reference (FourierHelix.lean Oracle.difference)
        z1 = complex(teeth[0]["z"]["re"], teeth[0]["z"]["im"])
        z2 = complex(teeth[1]["z"]["re"], teeth[1]["z"]["im"])
        difference = _comb_point(z1 - z2, "pair tip distance")
        formula = rho_mag * (2.0 * abs(_comb_phasor(x_ford).imag))
        pair_diff = {
            "z1_minus_z2": difference,
            "tip_distance": difference["abs"],
            "tip_distance_formula": round(_comb_finite(formula, "pair tip distance formula"), 12),
        }

    return {
        "tool": "fourier_comb",
        "standing": "exact_finite_computation (FourierHelix.lean, kernel v3.4.1 II.5 / II.23.9 / FF-3)",
        "inputs": {
            "N": N,
            "s": _frac_str(s_q),
            "t1": t1,
            "t2": t2,
            "m": m,
            "alpha": alpha_f,
            "n6": n6_f,
        },
        "comb": {
            "offsets": offsets,
            "stride": stride,
            "rho_magnitude": rho_mag,
            "y_reflected_v3_3_1": y_reflected,
            "carrier_half_turns_t1s": _frac_str(carrier_pi),
            "spread_x_t2s_over_N": _frac_str(x_ford),
            "z1_contact_phase_a": _frac_str(phase_addr_z1),
            "z1_effective_phase_half_turns": _frac_str(phase_z1_effective),
            "z1_tooth_present": -1 in offsets,
            "z1_on_real_axis": radius_is_zero or phase_addr_z1.denominator == 1,
            "aligned": aligned,
            "full_comb_closes": full_closes,
            "walk_endpoint": walk_pts[-1],
            "full_comb_closed_form": _comb_point(closed_form_endpoint, "closed-form endpoint"),
            "endpoint_vs_formula_err": _comb_magnitude(acc - closed_form_endpoint, "endpoint discrepancy"),
        },
        "ff3_ford_circle": {
            "address_x": _frac_str(x_ford),
            "reduced_p": _json_exact_int(x_ford.numerator),
            "reduced_q": _json_exact_int(x_ford.denominator),
            "radius_exact": _frac_str(ford_radius),
            "radius_float": float(ford_radius),
        },
        "pair_metrics_m2": pair_diff,
        "teeth": teeth,
        "walk_vertices": walk_pts,
    }


# ---------------------------------------------------------------------------
# Tool 2: farey_ford_orbit
# ---------------------------------------------------------------------------

def _ford_circle(q: Fraction) -> Dict[str, Any]:
    r = Fraction(1, 2 * q.denominator * q.denominator)
    return {
        "fraction": _frac_str(q),
        "p": _json_exact_int(q.numerator),
        "q": _json_exact_int(q.denominator),
        "center": [_frac_str(q), _frac_str(r)],
        "radius": _frac_str(r),
    }


def _ford_edge_classify(q1: Fraction, q2: Fraction) -> Dict[str, Any]:
    if q1 == q2:
        return {"from": _frac_str(q1), "to": _frac_str(q2), "kind": "stall", "det": 0, "kiss_point": None}
    det = q2.numerator * q1.denominator - q1.numerator * q2.denominator
    if abs(det) == 1:
        a, b = q1.numerator, q1.denominator
        c, d = q2.numerator, q2.denominator
        denom = b * b + d * d
        kx = Fraction(a * b + c * d, denom)
        ky = Fraction(1, denom)
        return {
            "from": _frac_str(q1),
            "to": _frac_str(q2),
            "kind": "tangent",
            "det": det,
            "kiss_point": {"x": _frac_str(kx), "y": _frac_str(ky)},
        }
    return {
        "from": _frac_str(q1),
        "to": _frac_str(q2),
        "kind": "break",
        "det": _json_exact_int(det),
        "kiss_point": None,
    }


def _stern_brocot_descent(q: Fraction) -> Dict[str, Any]:
    if q <= 0:
        raise ToolError("OUT_OF_RANGE", "Stern-Brocot descent requires a positive rational fraction")
    # Continued fraction and L/R word
    p, r = q.numerator, q.denominator
    cf: List[int] = []
    a, b = p, r
    while b != 0:
        cf.append(a // b)
        a, b = b, a % b

    # Exact L/R word (R = right / >1, L = left / <1) via standard Euclidean subtraction
    # and exact Farey parents (pL/qL, pR/qR) such that p/r = (pL+pR)/(qL+qR) and pR*qL - pL*qR = 1.
    pL, qL = 0, 1
    pR, qR = 1, 0
    word_runs: List[Tuple[str, int]] = []
    # Use continued fraction run lengths directly so huge denominators never loop
    for idx, coeff in enumerate(cf):
        steps = coeff if idx < len(cf) - 1 else coeff - 1
        if steps <= 0:
            continue
        if idx % 2 == 0:
            # R steps
            pL += steps * pR
            qL += steps * qR
            word_runs.append(("R", steps))
        else:
            # L steps
            pR += steps * pL
            qR += steps * qL
            word_runs.append(("L", steps))
    # Verify exact mediant
    assert pL + pR == p and qL + qR == r, "Stern-Brocot mediant mismatch"
    assert pR * qL - pL * qR == 1, "Stern-Brocot det mismatch"
    depth = sum(count for _, count in word_runs)
    word_str = "".join(direction * count for direction, count in word_runs) if depth <= 256 else None
    left_parent = _frac_str(Fraction(pL, qL))
    right_parent = "1/0" if qR == 0 else _frac_str(Fraction(pR, qR))
    return {
        "fraction": _frac_str(q),
        "continued_fraction": [_json_exact_int(coeff) for coeff in cf],
        "depth": _json_exact_int(depth),
        "word": word_str,
        "word_runs": [{"dir": direction, "count": _json_exact_int(count)} for direction, count in word_runs],
        "left_parent": left_parent,
        "right_parent": right_parent,
        "ford_circle": _ford_circle(q),
    }


def _matmul2(A: Tuple[Tuple[int, int], Tuple[int, int]], B: Tuple[Tuple[int, int], Tuple[int, int]]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    return (
        (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
        (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
    )


def farey_ford_orbit(
    fraction: Optional[Any] = None,
    farey_order: Optional[int] = None,
    address_path: Optional[List[Any]] = None,
    pen_word: Optional[str] = None,
) -> Dict[str, Any]:
    """Exact Stern-Brocot descent, Farey/Ford FF-3 kiss points, and SL(2,Z) pen matrix."""
    out: Dict[str, Any] = {
        "tool": "farey_ford_orbit",
        "standing": "exact_finite_computation (FF-3 lifted-data Ford map & SL(2,Z) exact integer matrices)",
    }
    if fraction is None and farey_order is None and address_path is None and pen_word is None:
        raise ToolError(
            "MISSING_ARGUMENT",
            "Supply at least one of: fraction, farey_order, address_path, pen_word",
        )

    if fraction is not None:
        q = _parse_fraction(fraction, "fraction")
        if q > 0:
            out["stern_brocot"] = _stern_brocot_descent(q)
        else:
            out["ford_circle"] = _ford_circle(q)

    if farey_order is not None:
        B = _require_int(farey_order, "farey_order", 1, MAX_FAREY_ORDER)
        # Generate exact Farey sequence F_B in [0, 1]
        seq: List[Fraction] = [Fraction(0, 1)]
        a, b, c, d = 0, 1, 1, B
        while c <= B:
            k = (B + b) // d
            a, b, c, d = c, d, k * c - a, k * d - b
            seq.append(Fraction(a, b))
        edges = [_ford_edge_classify(seq[i], seq[i + 1]) for i in range(len(seq) - 1)]
        out["farey_sequence"] = {
            "order_B": B,
            "count": len(seq),
            "fractions": [_frac_str(x) for x in seq],
            "all_edges_tangent": all(e["kind"] == "tangent" for e in edges),
            "edges": edges if B <= 15 else edges[:25],
            "edges_truncated": B > 15,
        }

    if address_path is not None:
        if not isinstance(address_path, list) or len(address_path) < 2 or len(address_path) > 512:
            raise ToolError("INVALID_ARGUMENT", "address_path must be a list of 2..512 rationals")
        qs = [_parse_fraction(v, f"address_path[{i}]") for i, v in enumerate(address_path)]
        edges = [_ford_edge_classify(qs[i], qs[i + 1]) for i in range(len(qs) - 1)]
        counts = {
            "tangent": sum(1 for e in edges if e["kind"] == "tangent"),
            "stall": sum(1 for e in edges if e["kind"] == "stall"),
            "break": sum(1 for e in edges if e["kind"] == "break"),
        }
        out["path_classification"] = {"counts": counts, "edges": edges}

    if pen_word is not None:
        if not isinstance(pen_word, str) or len(pen_word) > 512:
            raise ToolError("INVALID_ARGUMENT", "pen_word must be a string of length <= 512 using S, R, r, L, l")
        GENS = {
            "S": ((0, -1), (1, 0)),
            "R": ((1, 1), (0, 1)),
            "r": ((1, -1), (0, 1)),
            "L": ((1, 0), (1, 1)),
            "l": ((1, 0), (-1, 1)),
        }
        M = ((1, 0), (0, 1))
        for ch in pen_word:
            if ch.isspace():
                continue
            if ch not in GENS:
                raise ToolError("INVALID_ARGUMENT", f"Invalid pen_word symbol {ch!r}; allowed: S, R, r, L, l")
            M = _matmul2(M, GENS[ch])
        tr = M[0][0] + M[1][1]
        det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
        if M == ((1, 0), (0, 1)) or M == ((-1, 0), (0, -1)):
            iso_class = "identity"
        elif abs(tr) < 2:
            iso_class = "elliptic"
        elif abs(tr) == 2:
            iso_class = "parabolic"
        else:
            iso_class = "hyperbolic"
        # Image of 1/0 = inf is a/c; image of 0/1 is b/d; image of 1/1 is (a+b)/(c+d)
        def _mob(p: int, q: int) -> str:
            num = M[0][0] * p + M[0][1] * q
            den = M[1][0] * p + M[1][1] * q
            if den == 0:
                return "1/0"
            return _frac_str(Fraction(num, den))
        out["sl2z_pen"] = {
            "word": pen_word,
            "matrix": [[M[0][0], M[0][1]], [M[1][0], M[1][1]]],
            "det": det,
            "trace": tr,
            "isometry_class": iso_class,
            "images": {"inf": _mob(1, 0), "0": _mob(0, 1), "1": _mob(1, 1)},
        }

    return out


# ---------------------------------------------------------------------------
# Tool 3: ramanujan_spectrum
# ---------------------------------------------------------------------------

def _spectrum_float(value: Fraction) -> Optional[float]:
    try:
        return float(value)
    except OverflowError:
        return None


def _full_conductor_energies(
    vals: np.ndarray, facs: Sequence[Tuple[int, int]]
) -> Tuple[Dict[int, Fraction], Fraction]:
    # For d | N, fold samples into their residue classes modulo d.
    # Parseval on Z/dZ identifies d * sum(folded**2) / N with the
    # full energy from all conductors dividing d.
    N = vals.size
    cumulative_numerators: Dict[int, int] = {}

    def collect(folded: np.ndarray, factor_index: int) -> None:
        if factor_index == len(facs):
            d = folded.size
            cumulative_numerators[d] = d * int(np.dot(folded, folded))
            return
        p, a = facs[factor_index]
        collect(folded, factor_index + 1)
        for _ in range(a):
            folded = folded.reshape(p, -1).sum(axis=0)
            collect(folded, factor_index + 1)

    collect(vals, 0)
    total_energy = Fraction(cumulative_numerators[N], N)
    divisors_descending = sorted(cumulative_numerators, reverse=True)
    # Möbius inversion by differences between consecutive powers of each prime.
    for p, _ in facs:
        for d in divisors_descending:
            if d % p == 0:
                cumulative_numerators[d] -= cumulative_numerators[d // p]
    return {d: Fraction(numerator, N) for d, numerator in cumulative_numerators.items()}, total_energy


def _apply_local_matrices(tensor: np.ndarray, mats: Sequence[np.ndarray]) -> np.ndarray:
    out = tensor
    for axis, M in enumerate(mats):
        out = np.tensordot(M, out, axes=([1], [axis]))
        out = np.moveaxis(out, 0, axis)
    return out


def _flatten_bipartition(tensor: np.ndarray, cut_A: Tuple[int, ...]) -> np.ndarray:
    m = tensor.ndim
    cut_B = tuple(i for i in range(m) if i not in cut_A)
    perm = cut_A + cut_B
    tr = np.transpose(tensor, perm)
    dim_A = int(math.prod(tensor.shape[i] for i in cut_A))
    dim_B = int(math.prod(tensor.shape[i] for i in cut_B))
    return tr.reshape((dim_A, dim_B))


def _nontrivial_bipartitions(m: int) -> List[Tuple[int, ...]]:
    cuts: List[Tuple[int, ...]] = []
    for size in range(1, m):
        for comb in itertools.combinations(range(m), size):
            if 0 in comb:
                cuts.append(comb)
    return cuts


def _build_builtin_signal(signal: str, N: int, L: int, primes: List[int], exps: List[int]) -> np.ndarray:
    max_lim = max(L + 35, 3 * L + 5 if signal.startswith("collatz") else L + 35, N + 5)
    is_p, mu, lam, phi = arithmetic_sieve(max_lim)
    ns = np.arange(1, L + 1, dtype=np.int64)
    mu_arr = np.array(mu, dtype=np.int64)
    lam_arr = np.array(lam, dtype=np.int64)
    isp_arr = np.array(is_p, dtype=np.int64)
    phi_arr = np.array(phi, dtype=np.int64)

    if signal == "const_1":
        return np.ones(L, dtype=np.int64)
    if signal == "mobius":
        return mu_arr[1 : L + 1]
    if signal == "mobius_shift1":
        return mu_arr[2 : L + 2]
    if signal == "mobius_shift2":
        return mu_arr[3 : L + 3]
    if signal == "mobius_shift6":
        return mu_arr[7 : L + 7]
    if signal == "mobius_shift30":
        return mu_arr[31 : L + 31]
    if signal == "squarefree_ind":
        return mu_arr[1 : L + 1] ** 2
    if signal == "liouville":
        return lam_arr[1 : L + 1]
    if signal == "liouville_shift1":
        return lam_arr[2 : L + 2]
    if signal == "totient":
        return phi_arr[1 : L + 1]
    if signal == "sigma_1":
        s1 = np.zeros(L + 1, dtype=np.int64)
        for d in range(1, L + 1):
            s1[d::d] += d
        return s1[1 : L + 1]
    if signal == "ramanujan_cN":
        vals = np.ones(L, dtype=np.int64)
        for p, a in zip(primes, exps):
            C = ramanujan_prime_power(p, a)
            e_vec = np.zeros(L, dtype=np.int64)
            pe = p
            for _ in range(a):
                e_vec[pe - 1 :: pe] += 1
                pe *= p
            vals *= C[a, e_vec]
        return vals
    if signal == "prime_ind":
        return isp_arr[1 : L + 1]
    if signal == "twin_prime_ind":
        return (isp_arr[1 : L + 1] * isp_arr[3 : L + 3]).astype(np.int64)
    if signal == "goldbach_pairs":
        return np.array([1 if (n < N and is_p[n] and is_p[N - n]) else 0 for n in range(1, L + 1)], dtype=np.int64)
    if signal == "linear_ramp_n":
        return ns
    if signal == "quadratic_n2":
        return ns * ns
    if signal == "collatz_odd_mu":
        odd = ns % 2 == 1
        out = np.zeros(L, dtype=np.int64)
        out[odd] = mu_arr[3 * ns[odd] + 1]
        return out
    if signal == "collatz_odd_v2":
        odd = ns % 2 == 1
        out = np.zeros(L, dtype=np.int64)
        out[odd] = np.array([(int(v) & -int(v)).bit_length() - 1 for v in (3 * ns[odd] + 1)], dtype=np.int64)
        return out
    raise ToolError(
        "UNKNOWN_SIGNAL",
        f"Unknown builtin signal {signal!r}. Supported: const_1, mobius, mobius_shift1, mobius_shift2, "
        "mobius_shift6, mobius_shift30, squarefree_ind, liouville, liouville_shift1, totient, sigma_1, "
        "ramanujan_cN, prime_ind, twin_prime_ind, goldbach_pairs, linear_ramp_n, quadratic_n2, "
        "collatz_odd_mu, collatz_odd_v2",
    )


def ramanujan_spectrum(
    N: int,
    signal: str = "mobius",
    signal_values: Optional[List[int]] = None,
    L: Optional[int] = None,
    compute_cuts: bool = True,
) -> Dict[str, Any]:
    """Exact Rmk II.3a/II.3b signature tensor, E_q^line & E_q^full, and prime-cut Strassen Q-ranks."""
    N = _require_int(N, "N", 1, MAX_SPECTRUM_N)
    facs = factorize(N)
    primes = [p for p, _ in facs]
    exps = [a for _, a in facs]
    shape = tuple(a + 1 for a in exps) if facs else (1,)
    tau = int(math.prod(shape))
    if tau > MAX_DIVISOR_TAU:
        raise ToolError("OUT_OF_RANGE", f"tau(N)={tau} exceeds cap {MAX_DIVISOR_TAU}")

    if signal_values is not None:
        if not isinstance(signal_values, list) or not signal_values or len(signal_values) > MAX_SPECTRUM_L:
            raise ToolError("INVALID_ARGUMENT", f"signal_values must be a non-empty list of <= {MAX_SPECTRUM_L} integers")
        vals = np.array([_require_int(v, "signal_values[i]") for v in signal_values], dtype=object)
        L_eff = len(vals)
        sig_label = "custom"
    else:
        L_eff = N if L is None else _require_int(L, "L", 1, MAX_SPECTRUM_L)
        vals = _build_builtin_signal(signal, N, L_eff, primes, exps).astype(object)
        sig_label = signal

    # Signature indexing (1-based n = 1..L_eff; note n=N corresponds to 0 mod N on Z/NZ)
    if facs:
        strides = []
        st = 1
        for s in reversed(shape):
            strides.append(st)
            st *= s
        strides.reverse()
        sig_idx = np.zeros(L_eff + 1, dtype=np.int32)
        for p, a, stride in zip(primes, exps, strides):
            pe = p
            for _ in range(a):
                sig_idx[pe::pe] += stride
                pe *= p
        flat = np.zeros(tau, dtype=object)
        np.add.at(flat, sig_idx[1 : L_eff + 1], vals)
        X = flat.reshape(shape)
        C_locals = [ramanujan_prime_power(p, a).astype(object) for p, a in facs]
        U_locals = [local_unitary_bridge(p, a) for p, a in facs]
        S = _apply_local_matrices(X, C_locals)
    else:
        X = np.array([np.sum(vals)], dtype=object)
        S = X
        U_locals = [np.array([[1.0]])]

    # The energy normalizations below apply to a complete period.
    complete_period = (L_eff == N)
    e_full_by_q: Dict[int, Fraction] = {}
    parseval_full: Optional[Dict[str, Any]] = None
    parseval_line: Optional[Dict[str, Any]] = None
    if complete_period:
        e_full_by_q, total_signal_e = _full_conductor_energies(vals, facs)
        total_full_e = sum(e_full_by_q.values(), Fraction(0))
        full_diff = abs(total_signal_e - total_full_e)
        parseval_full = {
            "total_signal_energy_sum_sq": _spectrum_float(total_signal_e),
            "sum_E_q_full": _spectrum_float(total_full_e),
            "abs_diff": _spectrum_float(full_diff),
            "total_signal_energy_sum_sq_exact": _frac_str(total_signal_e),
            "sum_E_q_full_exact": _frac_str(total_full_e),
            "abs_diff_exact": _frac_str(full_diff),
            "holds_exact": full_diff == 0,
        }

    # Per-conductor table (sorted by q)
    hasse_scale = np.zeros(shape, dtype=np.float64)
    ram_scale = np.zeros(shape, dtype=np.float64)
    channels = []
    total_e_line = Fraction(0, 1)
    total_gcd_projection_e = Fraction(0, 1)
    for idx in itertools.product(*(range(s) for s in shape)):
        q = math.prod(p ** e for p, e in zip(primes, idx)) if facs else 1
        phi_q = math.prod(totient_prime_power(p, e) for p, e in zip(primes, idx)) if facs else 1
        phi_rem = math.prod(totient_prime_power(p, a - e) for p, a, e in zip(primes, exps, idx)) if facs else 1
        hasse_scale[idx] = math.sqrt(float(phi_rem))
        ram_scale[idx] = math.sqrt(float(N) * float(phi_q))
        sq_int = int(S[idx])
        xd_int = int(X[idx])
        e_line = Fraction(sq_int * sq_int, N * phi_q) if complete_period else None
        if e_line is not None:
            total_e_line += e_line
            total_gcd_projection_e += Fraction(xd_int * xd_int, phi_rem)
        row: Dict[str, Any] = {
            "q": q,
            "signature": list(idx),
            "X_sigma": _json_exact_int(xd_int),
            "S_q": _json_exact_int(sq_int),
            "phi_q": phi_q,
        }
        if e_line is not None:
            row["E_q_line_exact"] = _frac_str(e_line)
            e_full = e_full_by_q[q]
            row["E_q_line_float"] = _spectrum_float(e_line)
            row["E_q_full_exact"] = _frac_str(e_full)
            row["E_q_full_float"] = _spectrum_float(e_full)
        channels.append(row)
    channels.sort(key=lambda r: r["q"])
    if complete_period:
        # The gcd-class projection replaces the signal on each class by its mean.
        line_diff = abs(total_gcd_projection_e - total_e_line)
        parseval_line = {
            "gcd_class_projection_energy_exact": _frac_str(total_gcd_projection_e),
            "abs_diff_exact": _frac_str(line_diff),
            "holds_exact": line_diff == 0,
        }

    # Prime-bipartition Strassen exact Q-ranks & Thm II.3c unitary Schmidt entropies
    cuts_out: Optional[Dict[str, Any]] = None
    if compute_cuts and len(facs) >= 2 and len(facs) <= 6:
        # A common exact integer scale keeps the floating-point diagnostics
        # finite even when the unscaled tensors exceed the binary64 range.
        common_scale = max(1, max(map(abs, X.flat)), max(map(abs, S.flat)))
        X_norm = (X / common_scale).astype(np.float64) / hasse_scale
        S_norm = (S / common_scale).astype(np.float64) / ram_scale
        diff_u = _apply_local_matrices(X_norm, U_locals) - S_norm
        s_norm_max = float(np.max(np.abs(S_norm)))
        u_rel_err = float(np.max(np.abs(diff_u))) / s_norm_max if s_norm_max else 0.0
        cut_rows = []
        mismatches = 0
        max_sdiff = 0.0
        for cut in _nontrivial_bipartitions(len(facs)):
            clabel = (
                "{" + ",".join(str(primes[i]) for i in cut) + "}|{"
                + ",".join(str(primes[i]) for i in range(len(facs)) if i not in cut) + "}"
            )
            FX = _flatten_bipartition(X, cut)
            FS = _flatten_bipartition(S, cut)
            rX = exact_rank_int(FX.tolist())
            rS = exact_rank_int(FS.tolist())
            if rX != rS:
                mismatches += 1
            ent_X = schmidt_entropy(_flatten_bipartition(X_norm, cut))
            ent_S = schmidt_entropy(_flatten_bipartition(S_norm, cut))
            max_sdiff = max(max_sdiff, abs(ent_X - ent_S))
            cut_rows.append(
                {
                    "cut": clabel,
                    "shape": [int(FX.shape[0]), int(FX.shape[1])],
                    "max_rank": int(min(FX.shape)),
                    "exact_Q_rank": rX,
                    "schmidt_bits_unitary_II3c": round(ent_X, 6),
                }
            )
        cuts_out = {
            "num_cuts": len(cut_rows),
            "rank_invariance_mismatches_X_vs_S": mismatches,
            "unitary_diagnostics_arithmetic": "binary64 on commonly scaled tensors",
            "thm_II3c_U_bridge_rel_err": u_rel_err,
            "max_unitary_schmidt_diff_X_vs_S": max_sdiff,
            "cuts": cut_rows,
        }

    return {
        "tool": "ramanujan_spectrum",
        "standing": "exact_finite_computation (kernel v3.4.1 Rmk II.3a / II.3b / Thm II.3c)",
        "inputs": {
            "N": N,
            "L": L_eff,
            "complete_period": complete_period,
            "signal": sig_label,
            "window_policy": "complete_period_sum_inner_product" if complete_period else "unwindowed_1_to_L_sum_S_q_only",
        },
        "shell": {"primes": primes, "exps": exps, "shape": list(shape), "tau_N": tau, "phase_loss_dims_N_minus_tau": N - tau},
        "energy_summary": {
            "sum_E_q_line_exact": _frac_str(total_e_line) if complete_period else None,
            "sum_E_q_line_float": _spectrum_float(total_e_line) if complete_period else None,
            "parseval_E_q_full": parseval_full,
            "parseval_E_q_line": parseval_line,
            "float_display_policy": "binary64 rounding, null on overflow",
        },
        "prime_cuts": cuts_out,
        "channels": channels if tau <= 256 else channels[:64],
        "channels_truncated": tau > 256,
    }


# ---------------------------------------------------------------------------
# Tool 4: divisor_cat0
# ---------------------------------------------------------------------------

def _gromov_flag_check_subposet(subposet: List[int], primes: List[int]) -> Dict[str, Any]:
    """Check Gromov's flag condition at every vertex d of a down-closed divisor sub-poset."""
    vset = set(subposet)
    if 1 not in vset:
        raise ToolError("INVALID_ARGUMENT", "subposet must contain 1 for box-union flag check")
    # Downward-closure check (each divisor d in U has Div(d) subset U)
    missing_down = []
    for d in sorted(vset):
        for p in primes:
            if d % p == 0 and (d // p) not in vset:
                missing_down.append([d, d // p])
    # Flag check at every vertex d: consider up-directions P_up(d) = {p : d*p in U}
    # Link clique on S subset P_up(d) (|S| >= 2) exists iff all pairs d*p*q in U;
    # flag requires d * prod(S) in U.
    flag_failures = []
    for d in sorted(vset):
        up = [p for p in primes if (d * p) in vset]
        if len(up) < 3:
            continue
        # Find cliques of size >= 3 in the pairwise graph (p~q iff d*p*q in vset)
        for k in range(3, len(up) + 1):
            for comb in itertools.combinations(up, k):
                if all((d * p * q) in vset for p, q in itertools.combinations(comb, 2)):
                    prod_val = d * math.prod(comb)
                    if prod_val not in vset:
                        flag_failures.append({"vertex": d, "missing_cube_primes": list(comb), "missing_top": prod_val})
    return {
        "vertex_count": len(vset),
        "downward_closed": len(missing_down) == 0,
        "missing_down_edges": missing_down[:20],
        "flag_link_clean": (len(missing_down) == 0) and (len(flag_failures) == 0),
        "flag_failure_count": len(flag_failures),
        "flag_failures": flag_failures[:20],
    }


def divisor_cat0(
    N: int,
    vertex: Optional[int] = None,
    subposet: Optional[List[int]] = None,
) -> Dict[str, Any]:
    """Exact CAT(0) cube complex X(N), CAT(1) link Lk(d), mean width W(X(N)), Def 9.7 perimeter, and Gromov flag check."""
    N = _require_int(N, "N", 1, MAX_ORACLE_N)
    facs = factorize(N)
    primes = [p for p, _ in facs]
    exps = [a for _, a in facs]
    ns = [a + 1 for a in exps]
    m = len(facs)
    tau = int(math.prod(ns)) if facs else 1
    omega_big = sum(exps)

    # Exact f-vector: f_k(N) = sum_{|S|=k} prod_{j in S} a_j * prod_{j not in S} (a_j + 1)
    # Computed cleanly by polynomial multiplication prod_j ((a_j + 1) + a_j * x)
    poly = [1]
    for a in exps:
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] += c * (a + 1)
            nxt[i + 1] += c * a
        poly = nxt
    euler_chi = sum(((-1) ** k) * fk for k, fk in enumerate(poly))

    # Def 9.7 2D Minkowski-sum perimeter & planar mean width (MATHEMATICS.md A8.1-A8.2)
    perim_2d = 2.0 * sum(math.sin(math.pi / n) for n in ns)
    mean_width_2d = 0.5 * perim_2d
    squarefree = all(a == 1 for a in exps)
    area_2d_squarefree = (
        sum(abs(math.sin(2.0 * math.pi * (j - i) / m)) for i in range(m) for j in range(i + 1, m))
        if (squarefree and m >= 2)
        else (math.sin(2.0 * math.pi / ns[0]) / (2.0 * ns[0]) if m == 1 else None)
    )

    # CAT(1) vertex link Lk(d) (MATHEMATICS.md A1.5)
    link_info = None
    if vertex is not None:
        d = _require_int(vertex, "vertex", 1, N)
        if N % d != 0:
            raise ToolError("INVALID_ARGUMENT", f"vertex={d} does not divide N={N}")
        e_vec = []
        interior = 0
        join_factors = []
        for p, a in facs:
            e = 0
            tmp = d
            while tmp % p == 0:
                tmp //= p
                e += 1
            e_vec.append(e)
            if 0 < e < a:
                interior += 1
                join_factors.append({"p": p, "e": e, "a": a, "factor": "S0", "dirs": [f"{p}+", f"{p}-"]})
            elif e == 0:
                join_factors.append({"p": p, "e": e, "a": a, "factor": "point", "dirs": [f"{p}+"]})
            else:
                join_factors.append({"p": p, "e": e, "a": a, "factor": "point", "dirs": [f"{p}-"]})
        is_sphere = (m > 0) and (interior == m)
        link_info = {
            "vertex": d,
            "exponents": e_vec,
            "interior_seats": interior,
            "link_vertices": m + interior,
            "link_facets": 2 ** interior if m > 0 else 0,
            "link_dimension": m - 1,
            "is_sphere_S_{m-1}": is_sphere,
            "reduced_euler_char": ((-1) ** (m - 1)) if is_sphere else 0,
            "join_factors": join_factors,
        }

    sub_info = None
    if subposet is not None:
        if not isinstance(subposet, list) or not subposet or len(subposet) > MAX_DIVISOR_TAU:
            raise ToolError("INVALID_ARGUMENT", f"subposet must be a non-empty list of <= {MAX_DIVISOR_TAU} divisors of N")
        clean_sub = [_require_int(v, "subposet[i]", 1, N) for v in subposet]
        for v in clean_sub:
            if N % v != 0:
                raise ToolError("INVALID_ARGUMENT", f"subposet element {v} does not divide N={N}")
        sub_info = _gromov_flag_check_subposet(clean_sub, primes)

    return {
        "tool": "divisor_cat0",
        "standing": "exact_finite_computation (ATOM_VIEWER_MATHEMATICS_v0_9 A1.4-A1.7, A8.1-A8.2; NOTE v0.1.9)",
        "atom": {
            "N": N,
            "primes": primes,
            "exps": exps,
            "orders_n_j": ns,
            "omega_dim_X": m,
            "Omega_hyperplanes": omega_big,
            "tau_vertices": tau,
            "squarefree": squarefree,
            "sphere_link_vertex_count": int(math.prod(max(0, a - 1) for a in exps)) if facs else 0,
        },
        "cube_complex_X_N": {
            "f_vector": poly,
            "euler_characteristic": euler_chi,
            "is_cat0_box": True,
            "mean_width_box_W_exact": omega_big,
        },
        "def9_7_minkowski_envelope_2d": {
            "perimeter_2d": round(perim_2d, 12),
            "mean_width_2d_half_perimeter": round(mean_width_2d, 12),
            "box_vs_2d_mean_width_equal": squarefree,
            "area_closed_form": round(area_2d_squarefree, 12) if area_2d_squarefree is not None else None,
        },
        "vertex_link_CAT1": link_info,
        "subposet_flag_check": sub_info,
    }


# ---------------------------------------------------------------------------
# Tool 5: kashiwara_crystal
# ---------------------------------------------------------------------------

def _kashiwara_reading2_step(exps: List[int], caps: List[int], direction: str) -> Optional[int]:
    """K-rule (CRYSTAL.md §2 / Rmk 9.7j.1): word -^{e_i} +^{a_i-e_i}, cancel +- pairs.
    direction='f' (multiply by prime): leftmost surviving '+';
    direction='e' (divide by prime): rightmost surviving '-'."""
    stack: List[Tuple[str, int]] = []
    for idx, (e, a) in enumerate(zip(exps, caps)):
        for _ in range(e):
            if stack and stack[-1][0] == "+":
                stack.pop()
            else:
                stack.append(("-", idx))
        for _ in range(a - e):
            stack.append(("+", idx))
    if direction == "f":
        for ch, idx in stack:
            if ch == "+":
                return idx
        return None
    for ch, idx in reversed(stack):
        if ch == "-":
            return idx
    return None


def kashiwara_crystal(
    N: int,
    vertex: Optional[int] = None,
    convention: str = "K_inc",
    include_all_strings: bool = True,
) -> Dict[str, Any]:
    """Exact Reading 1 (sl2^{oplus m}, Rmk 9.7j) and Reading 2 (diagonal sl2 SCD, Rmk 9.7j.1)."""
    N = _require_int(N, "N", 1, MAX_ORACLE_N)
    if convention not in ("K_inc", "K_dec"):
        raise ToolError("INVALID_ARGUMENT", "convention must be 'K_inc' or 'K_dec'")
    facs_inc = factorize(N)
    tau = int(math.prod(a + 1 for _, a in facs_inc)) if facs_inc else 1
    omega_big = sum(a for _, a in facs_inc)

    # Reading 1 vertex readout (works for ANY N regardless of tau!)
    reading1_vertex = None
    if vertex is not None:
        d = _require_int(vertex, "vertex", 1, N)
        if N % d != 0:
            raise ToolError("INVALID_ARGUMENT", f"vertex={d} does not divide N={N}")
        per_prime = []
        omega_d = 0
        for p, a in facs_inc:
            e = 0
            tmp = d
            while tmp % p == 0:
                tmp //= p
                e += 1
            omega_d += e
            per_prime.append(
                {
                    "p": p,
                    "a_p": a,
                    "eps_p": e,
                    "phi_p": a - e,
                    "centered_weight_m_p": _frac_str(Fraction(2 * e - a, 2)),
                    "f_p_mul": (d * p) if e < a else None,
                    "e_p_div": (d // p) if e > 0 else None,
                }
            )
        reading1_vertex = {
            "vertex": d,
            "cofactor_xi": N // d,
            "Omega_d": omega_d,
            "total_weight_M": _frac_str(Fraction(2 * omega_d - omega_big, 2)),
            "diagonal_wt": omega_big - 2 * omega_d,
            "per_prime": per_prime,
        }

    # Reading 2 full symmetric chain decomposition (capped at MAX_CRYSTAL_TAU)
    reading2 = None
    if tau <= MAX_CRYSTAL_TAU and facs_inc:
        facs = facs_inc if convention == "K_inc" else list(reversed(facs_inc))
        primes = [p for p, _ in facs]
        caps = [a for _, a in facs]

        strings: List[List[int]] = []
        rank_counts: Dict[int, int] = {}
        for tup in itertools.product(*(range(a + 1) for a in caps)):
            exps = list(tup)
            r = sum(exps)
            rank_counts[r] = rank_counts.get(r, 0) + 1
            # Lowest-rank (bottom) element of a string has e_diag == None
            if _kashiwara_reading2_step(exps, caps, "e") is None:
                chain = []
                cur_exps = list(exps)
                cur_val = math.prod(p ** e for p, e in zip(primes, cur_exps))
                chain.append(cur_val)
                while True:
                    nxt_idx = _kashiwara_reading2_step(cur_exps, caps, "f")
                    if nxt_idx is None:
                        break
                    cur_exps[nxt_idx] += 1
                    cur_val *= primes[nxt_idx]
                    chain.append(cur_val)
                strings.append(chain)

        strings.sort(key=lambda ch: (-len(ch), ch[0]))
        # Clebsch-Gordan summand multiplicities: chain of length (2j+1) <-> V_j
        cg_mult: Dict[str, int] = {}
        for ch in strings:
            spin = _frac_str(Fraction(len(ch) - 1, 2))
            cg_mult[spin] = cg_mult.get(spin, 0) + 1

        # Rank counts W_r and Sperner width
        W_mid = rank_counts.get(omega_big // 2, 0)
        crystal_edges = sum(len(ch) - 1 for ch in strings)
        hasse_edges = sum(a * (tau // (a + 1)) for a in caps)

        # Verify FactorPath.upPath equality for K_dec longest string
        labels_asc = []
        for p, a in facs_inc:
            labels_asc.extend([p] * a)
        up_path = [1]
        for p in reversed(labels_asc):
            up_path.append(up_path[-1] * p)

        reading2 = {
            "convention": convention,
            "prime_order": primes,
            "string_count": len(strings),
            "sperner_width_W_mid": W_mid,
            "string_count_matches_sperner": len(strings) == W_mid,
            "crystal_edges": crystal_edges,
            "hasse_edges": hasse_edges,
            "clebsch_gordan_spins": cg_mult,
            "longest_string": strings[0],
            "longest_equals_FactorPath_upPath": strings[0] == up_path,
            "strings": strings if (include_all_strings and len(strings) <= 128) else strings[:20],
            "strings_truncated": (not include_all_strings) or (len(strings) > 128),
        }

    return {
        "tool": "kashiwara_crystal",
        "standing": "exact_finite_computation (kernel v3.4.1 Rmk 9.7j & Rmk 9.7j.1; CRYSTAL.md v0.1)",
        "atom": {"N": N, "tau_N": tau, "Omega_max": omega_big, "primes_asc": [p for p, _ in facs_inc]},
        "reading1_vertex": reading1_vertex,
        "reading2_scd": reading2,
    }


# ---------------------------------------------------------------------------
# Tool 6: factor_oracle_walk
# ---------------------------------------------------------------------------

def _probe(N: int, k: int) -> int:
    # Exact FactorSearch.probe N k = N / gcd(N, k!), computed by modular factorial stride
    x = 1 % N
    for j in range(1, k + 1):
        x = (j * x) % N
        if x == 0:
            break
    return N // math.gcd(N, x)


def _first_label_oracle(n: int) -> Tuple[int, Dict[str, Any]]:
    """Exact FactorSearch.Path.firstLabel (FactorPath.lean) for n >= 2."""
    sq = math.isqrt(n)
    end_ord = _probe(n, sq)
    if end_ord == n:
        return n, {"shell": n, "sqrt_k": sq, "endpoint_order": end_ord, "certified_prime": True, "first_drop_p": n, "next_shell": 1}
    # Scan from k = 0 for first shorter orbit (exact FactorSearch.firstDrop)
    x = 1 % n
    k = 0
    while True:
        ord_k = n // math.gcd(n, x)
        if ord_k < n:
            return k, {
                "shell": n,
                "sqrt_k": sq,
                "endpoint_order": end_ord,
                "certified_prime": False,
                "first_drop_p": k,
                "next_shell": ord_k,
            }
        k += 1
        x = (k * x) % n


def factor_oracle_walk(
    N: int,
    alg2_s: Optional[int] = None,
    alg3_pair: Optional[List[int]] = None,
) -> Dict[str, Any]:
    """Exact FactorSearch / FactorPath phase-order walk + ALG-1/2/3/5 readouts."""
    N = _require_int(N, "N", 1, MAX_ORACLE_N)
    # Cap factorial-stride sqrt scan to keep response instant (sqrt(N) <= 10^6 => N <= 10^12)
    labels: List[int] = []
    steps: List[Dict[str, Any]] = []
    cur = N
    while cur >= 2:
        p, info = _first_label_oracle(cur)
        labels.append(p)
        steps.append(info)
        cur //= p

    down_path = [N]
    for p in labels:
        down_path.append(down_path[-1] // p)
    up_path = [1]
    for p in reversed(labels):
        up_path.append(up_path[-1] * p)
    distinct_dirs = sorted(set(labels))

    # ALG-5 dyadic valuation ladder: step t2 = 2^j until spread zeros go off-lattice
    v2_rungs = []
    j = 0
    while True:
        # Spread zero s = N*(2k+1)/2^{j+1} is integer iff 2^{j+1} | N
        absorbed = (N % (1 << (j + 1))) == 0
        v2_rungs.append({"j": j, "t2": 1 << j, "spread_zeros_absorbed": absorbed})
        if not absorbed:
            break
        j += 1

    # Optional ALG-2 cyclotomic orders at integer spin alg2_s
    alg2_out = None
    if alg2_s is not None:
        s_val = _require_int(alg2_s, "alg2_s", 1, MAX_ORACLE_N)
        d = math.gcd(s_val, N)
        p_red = s_val // d
        q_red = N // d
        alg2_out = {
            "s": s_val,
            "N": N,
            "gcd": d,
            "alg1_divisor_contact": (N % 1 == 0) and (s_val % N == 0),
            "m0": (2 * q_red) // math.gcd(p_red, 2 * q_red),
            "m_plot": (2 * N) // math.gcd((N - 1) * s_val, 2 * N),
            "m1": q_red,
        }

    # Optional ALG-3 continuous winding ratio for N1 | N2 | N
    alg3_out = None
    if alg3_pair is not None:
        if not isinstance(alg3_pair, list) or len(alg3_pair) != 2:
            raise ToolError("INVALID_ARGUMENT", "alg3_pair must be [N1, N2]")
        n1 = _require_int(alg3_pair[0], "alg3_pair[0]", 1, N)
        n2 = _require_int(alg3_pair[1], "alg3_pair[1]", 1, N)
        if n2 % n1 != 0 or N % n2 != 0:
            raise ToolError("INVALID_ARGUMENT", f"ALG-3 requires N1 | N2 | N (got {n1}, {n2}, {N})")
        ell = N // n2
        r = n2 // n1
        dtheta_over_pi = ell * (r - 1)
        is_atomic = len(factorize(r)) == 1 and factorize(r)[0][1] == 1
        alg3_out = {
            "N1": n1,
            "N2": n2,
            "spin_s": N,
            "ell": ell,
            "ratio_r": r,
            "delta_theta_over_pi": dtheta_over_pi,
            "atomic_hasse_cover": is_atomic,
        }

    return {
        "tool": "factor_oracle_walk",
        "standing": "exact_finite_computation (factorial-oracle FactorSearch.lean & FactorPath.lean; kernel ALG-1/2/3/5)",
        "N": N,
        "labels": labels,
        "distinct_directions": distinct_dirs,
        "downPath": down_path,
        "upPath": up_path,
        "replay_every_shell_ok": up_path == list(reversed(down_path)),
        "cat0_bridge": {
            "dim_X_N_omega": len(distinct_dirs),
            "mean_width_W_X_N_Omega": len(labels),
        },
        "alg5_dyadic_ladder": {
            "v2_N": j,
            "rungs": v2_rungs,
            "scope_note": "resident pair-only dyadic instrument (ALG-5 S3); no factoring advantage claimed",
        },
        "oracle_steps": steps,
        "alg2_readout": alg2_out,
        "alg3_winding": alg3_out,
    }


# ---------------------------------------------------------------------------
# Tool 7: arithmetic_fourier_energy
# ---------------------------------------------------------------------------

def arithmetic_fourier_energy(X: int, B: int = 1, top_terms: int = 10) -> Dict[str, Any]:
    """Exact rational ||D_{X,B}||_nu^2 = sum_{r<=X, (r,B)=1} j(r) S_B(floor(X/r))^2."""
    X = _require_int(X, "X", 1, MAX_ENERGY_X)
    B = _require_int(B, "B", 1, 10**9)
    top_terms = _require_int(top_terms, "top_terms", 0, 50)

    is_p, mu, _, _ = arithmetic_sieve(X)
    # Prefix Mertens M(t) for t = 0..X
    M = [0] * (X + 1)
    acc = 0
    for n in range(1, X + 1):
        acc += mu[n]
        M[n] = acc

    # Precompute S_B(t) = sum_{k<=t, (k,B)=1} M(floor(t/k)) / k only at needed quotients floor(X/r)
    needed_t = sorted(set(X // r for r in range(1, X + 1) if math.gcd(r, B) == 1))
    coprime_ks = [k for k in range(1, X + 1) if math.gcd(k, B) == 1]

    S_cache: Dict[int, Fraction] = {}
    for t in needed_t:
        s_val = Fraction(0, 1)
        for k in coprime_ks:
            if k > t:
                break
            mk = M[t // k]
            if mk != 0:
                s_val += Fraction(mk, k)
        S_cache[t] = s_val

    # Compute j(r) = prod_{p|r} (1 - 1/p^2) by smallest prime factor sieve
    spf = list(range(X + 1))
    for i in range(2, math.isqrt(X) + 1):
        if spf[i] == i:
            for j_idx in range(i * i, X + 1, i):
                if spf[j_idx] == j_idx:
                    spf[j_idx] = i

    j_num = [1] * (X + 1)
    j_den = [1] * (X + 1)
    for r in range(2, X + 1):
        p = spf[r]
        prev = r // p
        if prev % p == 0:
            j_num[r] = j_num[prev]
            j_den[r] = j_den[prev]
        else:
            j_num[r] = j_num[prev] * (p * p - 1)
            j_den[r] = j_den[prev] * (p * p)

    total = Fraction(0, 1)
    term_rows: List[Tuple[float, int, Fraction, Fraction, Fraction]] = []
    coprime_r_count = 0
    for r in range(1, X + 1):
        if math.gcd(r, B) != 1:
            continue
        coprime_r_count += 1
        jr = Fraction(j_num[r], j_den[r])
        st = S_cache[X // r]
        contrib = jr * st * st
        total += contrib
        if top_terms > 0:
            term_rows.append((float(contrib), r, jr, st, contrib))

    term_rows.sort(key=lambda row: -row[0])
    top_list = [
        {
            "r": r,
            "floor_X_div_r": X // r,
            "j_r": _frac_str(jr),
            "S_B_exact": _frac_str(st),
            "contribution_exact": _frac_str(contrib),
            "contribution_float": float(contrib),
        }
        for _, r, jr, st, contrib in term_rows[:top_terms]
    ]

    sx = S_cache[X]
    return {
        "tool": "arithmetic_fourier_energy",
        "standing": "exact_finite_computation (ARITHMETIC_FOURIER_LEAN_WRITEUP_v0_3_3_2; exact identity, no unconditional RH bound claimed)",
        "inputs": {"X": X, "B": B},
        "M_X": M[X],
        "S_B_X_exact": _frac_str(sx),
        "S_B_X_float": float(sx),
        "S_B_X_squared_float": float(sx * sx),
        "energy_exact": _frac_str(total),
        "energy_float": float(total),
        "energy_over_X": float(total) / float(X),
        "coprime_r_count": coprime_r_count,
        "energy_ge_SB_sq_check": total >= sx * sx,
        "top_terms": top_list,
    }
