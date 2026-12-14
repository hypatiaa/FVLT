"""FVLT Fourier v0.2.1 — Exact Pen, Horocycle, Fraction-Link, Rosette, Coxeter-Walk,
and Curvature-Sphere Pen modules.

Mirrors the exact math cores of:
  8.  mertens_pen              (mertens_pen_viewer_v0_2.html, fvlt_pen_sketchbook_v0_4.html)
  9.  gauss_pen                (FVLT_PEN_GAUSS_BRIDGE_SPEC/pen_gauss_exact_check.py, fvlt_pen_sketchbook_v0_4.html)
  10. cayley_horocycle_disk    (cayley_horocycle_disk_v0_1.html, farey_horocycle_disk_v0_4.html)
  11. fraction_link            (fraction_link_v0_1.html)
  12. rosette_picker_automaton (fvlt_rosette_picker_v0_2_16.html, fvlt_rosette_automaton_v0_1_3.html)
  13. atom_coxeter_walk        (walk_div30030_v0_8_2.html)
  14. curvature_sphere_pen     (rule30_curvature_pen_v0_3_5.html, rule30_squeeze_sphere_pen_v0_1_15.html)

Pure read-only computation. Exact integer / Fraction / cyclotomic Q(zeta_M)
arithmetic wherever exact algebra exists; floating-point coordinates clearly
marked as drawing/display register.
"""

from __future__ import annotations

import cmath
import math
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

import engine

MAX_MERTENS_N = 2000
MAX_GAUSS_X = 100_000
MAX_GAUSS_Q = 5000
MAX_FRANEL_N = 400
MAX_ZAGIER_H = 10**9
MAX_PICKER_M = 500
MAX_AUTOMATON_W = 200
MAX_AUTOMATON_S = 100_000
MAX_WALK_STEPS = 4096
MAX_CURV_STEPS = 4096


def _frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def _legendre(n: int, q: int) -> int:
    """Exact Legendre symbol (n/q) for odd prime q, matching fvlt_pen_sketchbook_v0_4."""
    n = n % q
    if n == 0:
        return 0
    r = pow(n, (q - 1) // 2, q)
    return 1 if r == 1 else -1


def _wilson_sign(c: int) -> int:
    """Gauss's generalization of Wilson's theorem: product of units mod c as +1 or -1."""
    if c == 1:
        return 1
    if c == 2:
        return -1
    pr = 1
    for a in range(1, c):
        if math.gcd(a, c) == 1:
            pr = (pr * a) % c
    return -1 if pr == c - 1 else 1


def _big_log(x: int) -> float:
    s = str(x)
    head = float(s[:15])
    return math.log(head) + (len(s) - min(15, len(s))) * math.log(10.0)


def _farey_list(n: int) -> List[Tuple[int, int]]:
    """Exact Farey sequence F_n in [0, 1] as [(a, b), ...]."""
    out: List[Tuple[int, int]] = [(0, 1)]
    a, b, c, d = 0, 1, 1, n
    while c <= n:
        k = (n + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
        out.append((a, b))
    return out


# ---------------------------------------------------------------------------
# Tool 8: mertens_pen
# ---------------------------------------------------------------------------

def mertens_pen(
    N: int,
    include_rings: bool = True,
    include_franel_walk: bool = False,
) -> Dict[str, Any]:
    """Exact Mertens Pen tower (mertens_pen_viewer_v0_2.html) + optional Franel-order walk."""
    N = engine._require_int(N, "N", 1, MAX_MERTENS_N)
    is_p, mu, _, _ = engine.arithmetic_sieve(N)

    M = 0
    L = 1
    F = 1
    worst = 0.0
    rings: List[Dict[str, Any]] = []
    px, py = 0.0, 0.0

    for c in range(1, N + 1):
        phi_c = 0
        for a in range(1, c + 1):
            if math.gcd(a, c) == 1:
                t = 2.0 * math.pi * a / c
                px += math.cos(t)
                py += math.sin(t)
                phi_c += 1
        mc = mu[c]
        M += mc
        err = math.hypot(px - M, py)
        if err > worst:
            worst = err
        px = float(M)
        py = 0.0
        L = (L * c) // math.gcd(L, c)
        F *= c
        wob = _big_log(L) - c
        if include_rings and (N <= 120 or c <= 20 or c > N - 20):
            rings.append(
                {
                    "c": c,
                    "mu": mc,
                    "M": M,
                    "phi": phi_c,
                    "wilson_sign": _wilson_sign(c),
                    "prime": is_p[c],
                    "log_lcm_minus_c": round(wob, 9),
                    "ring_landing_err": err,
                }
            )

    franel_info = None
    if include_franel_walk:
        if N > MAX_FRANEL_N:
            raise engine.ToolError("OUT_OF_RANGE", f"include_franel_walk requires N <= {MAX_FRANEL_N}")
        Fseq = _farey_list(N)[1:]  # (0, 1]
        m = len(Fseq)
        sx = 0.0
        sy = 0.0
        sum_delta_sq = Fraction(0, 1)
        sum_abs_delta = Fraction(0, 1)
        for idx, (a, b) in enumerate(Fseq, start=1):
            th = 2.0 * math.pi * a / b
            sx += math.cos(th)
            sy += math.sin(th)
            delta = Fraction(a, b) - Fraction(idx, m)
            sum_delta_sq += delta * delta
            sum_abs_delta += abs(delta)
        franel_info = {
            "farey_count_m": m,
            "farey_walk_endpoint": {"re": round(sx, 12), "im": round(sy, 12)},
            "matches_M_N_err": math.hypot(sx - M, sy),
            "sum_delta_sq_float": float(sum_delta_sq),
            "sum_abs_delta_float": float(sum_abs_delta),
            "sum_delta_sq_exact": _frac_str(sum_delta_sq) if N <= 30 else None,
        }

    return {
        "tool": "mertens_pen",
        "standing": "exact_finite_computation (mertens_pen_viewer_v0_2.html MATH-CORE; fvlt_pen_sketchbook_v0_4 Franel identity)",
        "inputs": {"N": N, "include_franel_walk": include_franel_walk},
        "summary": {
            "M_N": M,
            "mu_N": mu[N],
            "wilson_sign_N": _wilson_sign(N),
            "lcm_digits": len(str(L)),
            "lcm_exact": str(L) if N <= 60 else None,
            "factorial_digits": len(engine._int_decimal(F)),
            "chebyshev_wobble_log_lcm_minus_N": round(_big_log(L) - N, 9),
            "M_over_sqrt_N": round(M / math.sqrt(N), 9),
            "max_float_ring_landing_err": worst,
        },
        "franel_order_walk": franel_info,
        "rings": rings if include_rings else None,
        "rings_truncated": include_rings and N > 120,
    }


# ---------------------------------------------------------------------------
# Tool 9: gauss_pen
# ---------------------------------------------------------------------------

def _poly_divmod(num: List[int], den: List[int]) -> Tuple[List[int], List[int]]:
    num = list(num)
    out = [0] * max(len(num) - len(den) + 1, 1)
    for i in range(len(num) - len(den), -1, -1):
        c = num[i + len(den) - 1]
        if c:
            out[i] = c
            for j, dc in enumerate(den):
                num[i + j] -= c * dc
    return out, num[: len(den) - 1]


_CYC_CACHE: Dict[int, List[int]] = {}


def _cyclotomic_poly(n: int) -> List[int]:
    if n in _CYC_CACHE:
        return _CYC_CACHE[n]
    p = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            p, r = _poly_divmod(p, _cyclotomic_poly(d))
            assert not any(r)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    _CYC_CACHE[n] = p
    return p


class _CycField:
    """Exact Q(zeta_M) arithmetic over integer coefficient arrays (pen_gauss_exact_check.py)."""

    def __init__(self, M: int) -> None:
        self.M = M
        self.phi = _cyclotomic_poly(M)

    def zero(self) -> List[int]:
        return [0] * self.M

    def z(self, k: int) -> List[int]:
        v = self.zero()
        v[k % self.M] = 1
        return v

    def const(self, c: int) -> List[int]:
        v = self.zero()
        v[0] = c
        return v

    def add(self, a: List[int], b: List[int]) -> List[int]:
        return [x + y for x, y in zip(a, b)]

    def mul(self, a: List[int], b: List[int]) -> List[int]:
        M = self.M
        out = [0] * M
        nz = [(j, y) for j, y in enumerate(b) if y]
        for i, x in enumerate(a):
            if x:
                for j, y in nz:
                    out[(i + j) % M] += x * y
        return out

    def conj(self, a: List[int]) -> List[int]:
        return [a[(-k) % self.M] for k in range(self.M)]

    def eq(self, a: List[int], b: List[int]) -> bool:
        d = [x - y for x, y in zip(a, b)]
        _, r = _poly_divmod(d, self.phi)
        return not any(r)


def _prim_root_prime(p: int) -> int:
    if p == 2:
        return 1
    facs = [q for q, _ in engine.factorize(p - 1)]
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in facs):
            return g
    raise RuntimeError(f"No primitive root for prime {p}")


def gauss_pen(
    q: int,
    a: int = 1,
    X: Optional[int] = None,
    weight: str = "leg",
    char_index: Optional[int] = None,
    exact_cyclotomic_check: bool = True,
) -> Dict[str, Any]:
    """Weighted Gauss / Sketchbook pen W(X; a/q, w) + exact Q(zeta_M) Gauss-sum laws (E1-E7)."""
    q = engine._require_int(q, "q", 1, MAX_GAUSS_Q)
    a = engine._require_int(a, "a", -10**9, 10**9)
    X_eff = q if X is None else engine._require_int(X, "X", 1, MAX_GAUSS_X)
    if weight not in ("leg", "mu", "absmu", "one", "principal", "dirichlet"):
        raise engine.ToolError(
            "INVALID_ARGUMENT",
            "weight must be one of: leg, mu, absmu, one, principal, dirichlet",
        )

    is_q_prime = _is_prime(q)
    if weight == "leg" and not (is_q_prime and q >= 3):
        raise engine.ToolError("INVALID_ARGUMENT", f"weight='leg' requires odd prime q (got q={q})")
    if weight == "dirichlet" and not is_q_prime:
        raise engine.ToolError("INVALID_ARGUMENT", f"weight='dirichlet' requires prime q (got q={q})")

    # Build weights w(1..X_eff)
    c_re = [math.cos(2.0 * math.pi * k / q) for k in range(q)]
    c_im = [math.sin(2.0 * math.pi * k / q) for k in range(q)]

    exact_laws: Optional[Dict[str, Any]] = None
    counts_int: Optional[List[int]] = None

    if weight == "dirichlet":
        k_idx = int(q > 2) if char_index is None else engine._require_int(char_index, "char_index", 0, q - 2)
        g_root = _prim_root_prime(q)
        dlog = {pow(g_root, e, q): e for e in range(q - 1)} if q > 2 else {1: 0}
        chi_exp = {y: (k_idx * dlog[y]) % (q - 1) if (y % q != 0 and q > 2) else (0 if y % q != 0 else None) for y in range(q)}
        x_end, y_end = 0.0, 0.0
        for n in range(1, X_eff + 1):
            e = chi_exp[n % q]
            if e is None:
                continue
            ang = (2.0 * math.pi * e / (q - 1) if q > 2 else 0.0) + (2.0 * math.pi * ((a * n) % q) / q)
            x_end += math.cos(ang)
            y_end += math.sin(ang)

        # Exact Q(zeta_M) check of E1-E5 when q <= 47 (exact integer polynomial arithmetic, zero floats)
        if exact_cyclotomic_check and q <= 47 and X_eff == q:
            M = (q * (q - 1)) // math.gcd(q, q - 1) if q > 2 else 2
            F = _CycField(M)
            s_chi = M // (q - 1) if q > 2 else 0
            s_add = M // q

            def hat_cyc(d_val: int) -> List[int]:
                acc = F.zero()
                for y in range(q):
                    e = chi_exp[y]
                    if e is not None:
                        acc = F.add(acc, F.z(e * s_chi + ((y * d_val) % q) * s_add))
                return acc

            h1 = hat_cyc(1)
            ha = hat_cyc(a)
            h0 = hat_cyc(0)
            is_princ = (k_idx == 0)
            if not is_princ:
                norm_sq_eq_p = F.eq(F.mul(h1, F.conj(h1)), F.const(q))
                vanishes_at_0 = F.eq(h0, F.zero())
                rot_ok = None
                if a % q != 0:
                    inv_e = (-chi_exp[a % q]) % (q - 1) if q > 2 else 0
                    rot_ok = F.eq(ha, F.mul(F.z(inv_e * s_chi), h1))
                exact_laws = {
                    "field_Q_zeta_M": M,
                    "character_index_k": k_idx,
                    "primitive_root_g": g_root,
                    "is_principal": False,
                    "E2_rotation_exact": rot_ok,
                    "E3_vanishes_at_0_exact": vanishes_at_0,
                    "E4_norm_sq_equals_p_exact": norm_sq_eq_p,
                }
            else:
                ram_val = (q - 1) if (a % q == 0) else -1
                exact_laws = {
                    "field_Q_zeta_M": M,
                    "character_index_k": 0,
                    "is_principal": True,
                    "E5_ramanujan_principal_exact": F.eq(ha, F.const(ram_val)),
                    "principal_value": ram_val,
                }
    else:
        _, mu, _, _ = engine.arithmetic_sieve(X_eff) if weight in ("mu", "absmu") else ([], [], [], [])
        counts_int = [0] * q
        x_end, y_end = 0.0, 0.0
        for n in range(1, X_eff + 1):
            if weight == "leg":
                w = _legendre(n, q)
            elif weight == "mu":
                w = mu[n]
            elif weight == "absmu":
                w = abs(mu[n])
            elif weight == "principal":
                w = 1 if math.gcd(n, q) == 1 else 0
            else:
                w = 1
            if w != 0:
                counts_int[n % q] += w
                k = (a * n) % q
                x_end += w * c_re[k]
                y_end += w * c_im[k]

        if exact_cyclotomic_check and X_eff == q:
            if weight == "leg" and q <= 101:
                F = _CycField(q)
                g_elem = F.zero()
                for y in range(1, q):
                    lg = _legendre(y, q)
                    if lg != 0:
                        g_elem = F.add(g_elem, [lg * v for v in F.z((a * y) % q)])
                chi_neg1 = 1 if (q % 4 == 1) else -1
                g_sq_ok = F.eq(F.mul(g_elem, g_elem), F.const(chi_neg1 * q))
                norm_ok = F.eq(F.mul(g_elem, F.conj(g_elem)), F.const(q))
                exact_laws = {
                    "field_Q_zeta_q": q,
                    "chi_minus_1": chi_neg1,
                    "E4_norm_sq_equals_q_exact": norm_ok,
                    "E7_quadratic_square_equals_chi_neg1_q_exact": g_sq_ok,
                }
            elif weight == "principal" and math.gcd(a, q) == 1:
                _, mu_q, _, _ = engine.arithmetic_sieve(q)
                # The endpoint is a product of prime-power Ramanujan sums at unit arguments.
                principal_endpoint = math.prod(
                    int(engine.ramanujan_prime_power(p, e)[e, 0]) for p, e in engine.factorize(q)
                )
                exact_laws = {
                    "principal_endpoint_equals_mu_q": principal_endpoint == mu_q[q],
                    "mu_q": mu_q[q],
                }

    rad = math.hypot(x_end, y_end)
    return {
        "tool": "gauss_pen",
        "standing": "exact_finite_computation (FVLT_PEN_GAUSS_BRIDGE_SPEC E1-E7; fvlt_pen_sketchbook_v0_4)",
        "inputs": {"q": q, "a": a, "X": X_eff, "weight": weight, "char_index": char_index},
        "endpoint": {
            "re": 0.0 if abs(x_end) < 1e-12 else round(x_end, 12),
            "im": 0.0 if abs(y_end) < 1e-12 else round(y_end, 12),
            "abs": round(rad, 12),
            "abs_sq": round(rad * rad, 12),
            "abs_over_sqrt_X": round(rad / math.sqrt(X_eff), 12),
        },
        "exact_cyclotomic_laws": exact_laws,
        "residue_class_sums": counts_int if (counts_int is not None and q <= 64) else None,
        "residue_class_sums_truncated": counts_int is not None and q > 64,
    }


# ---------------------------------------------------------------------------
# Tool 10: cayley_horocycle_disk
# ---------------------------------------------------------------------------

def _cayley_w(X: Fraction, Y: Fraction) -> Tuple[Fraction, Fraction]:
    """Exact rational Cayley map w(X + iY) = ((X^2+Y^2-1)/(X^2+(Y+1)^2), -2X/(X^2+(Y+1)^2))."""
    Y1 = Y + 1
    den = X * X + Y1 * Y1
    return (X * X + Y * Y - 1) / den, (-2 * X) / den


def _two_coprime_squares(H: int) -> List[List[int]]:
    reps = []
    q = 1
    while q * q < H:
        rem = H - q * q
        s = math.isqrt(rem)
        if s >= q and s * s == rem and math.gcd(q, s) == 1:
            reps.append([q, s])
        q += 1
    return reps


def cayley_horocycle_disk(
    n: int = 8,
    H: Optional[int] = None,
    franel_n: Optional[int] = None,
    zagier_Y: Optional[int] = None,
) -> Dict[str, Any]:
    """Exact Cayley disk map, horocycle Im z = 1/H Ford crossings & kisses, exact Franel-Landau D(n), Zagier bounds."""
    n = engine._require_int(n, "n", 1, 60)
    H_val = (n * n) if H is None else engine._require_int(H, "H", 2, MAX_ZAGIER_H)

    # Horocycle Im z = 1/H in Cayley disk: maps to circle tangent to (1, 0) passing through w(0 + i/H) = ((1/H^2 - 1)/(1/H^2 + 2/H + 1), 0) = ((1 - H)/(1 + H), 0)
    # Wait: let's check exact formula: w(i/H) = ((1 - H^2)/(1+H)^2, 0) = ((1 - H)/(1 + H), 0).
    # Circle has endpoints (1, 0) and ((1-H)/(1+H), 0), so centre = (1/(1+H), 0), radius = H/(1+H)?
    # Check: 1 - 1/(1+H) = H/(1+H), and 1/(1+H) - H/(1+H) = (1-H)/(1+H)! YES!
    # Wait: verify with w(X + i/H) at X=1: (1 + 1/H^2 - 1)/(1 + (1+1/H)^2) = 1/(H^2 + (H+1)^2), y = -2H^2/(H^2+(H+1)^2).
    # Distance to (1/(H+1), 0): let's check directly: centre_x = 1/(H+1), r = H/(H+1)!
    hc = Fraction(1, H_val + 1)
    hr = Fraction(H_val, H_val + 1)

    # Crossed Ford circles q^2 < H => q <= isqrt(H - 1)
    qmax = math.isqrt(H_val - 1)
    _, _, _, phi = engine.arithmetic_sieve(max(qmax, n, 2))
    crossed_fractions = sum(phi[q] for q in range(1, qmax + 1))
    touches_exact = (math.isqrt(H_val) ** 2 == H_val)
    touch_q = math.isqrt(H_val) if touches_exact else None

    # Exact rational kisses across all Farey edges up to order n (matching kissPairs(n) in cayley_horocycle_disk_v0_1.html)
    seen_edges = set()
    kiss_pairs: List[Tuple[Tuple[int, int], Tuple[int, int]]] = []
    for k in range(1, n + 1):
        Fk = _farey_list(k)
        for i in range(len(Fk) - 1):
            ek = (Fk[i], Fk[i + 1])
            if ek not in seen_edges:
                seen_edges.add(ek)
                kiss_pairs.append(ek)
    kisses_on_H = []
    sample_kisses = []
    for i, ((a, q), (c, s)) in enumerate(kiss_pairs):
        m = q * q + s * s
        kx = Fraction(a * q + c * s, m)
        ky = Fraction(1, m)
        wx, wy = _cayley_w(kx, ky)
        rec = {
            "pair": [f"{a}/{q}", f"{c}/{s}"],
            "m_denom": m,
            "z_kiss": [_frac_str(kx), _frac_str(ky)],
            "w_cayley": [_frac_str(wx), _frac_str(wy)],
            "on_horocycle_H": m == H_val,
        }
        if i < 6:
            sample_kisses.append(rec)
        if m == H_val:
            kisses_on_H.append(rec)

    coprime_sq = _two_coprime_squares(H_val) if H_val <= 10**6 else None

    # Exact Franel-Landau D(nF) = sum_{i=1}^m |r_i - i/m| (grouped exact Fraction, cayley_horocycle_disk_v0_1.html Dexact)
    franel_out = None
    if franel_n is not None:
        nF = engine._require_int(franel_n, "franel_n", 1, MAX_FRANEL_N)
        Ff = _farey_list(nF)[1:]
        mF = len(Ff)
        Sb = [0] * (nF + 1)
        for idx, (a, b) in enumerate(Ff, start=1):
            Sb[b] += abs(a * mF - idx * b)
        L = 1
        for b in range(2, nF + 1):
            L = (L * b) // math.gcd(L, b)
        num = sum(Sb[b] * (L // b) for b in range(1, nF + 1) if Sb[b])
        D_exact = Fraction(num, mF * L)
        SCALE = 10**15
        # Certified lower/upper integer bounds on (D / sqrt(nF)) * 10^15
        v_lo = math.isqrt((D_exact.numerator * D_exact.numerator * SCALE * SCALE) // (D_exact.denominator * D_exact.denominator * nF))
        franel_out = {
            "n": nF,
            "m_fractions": mF,
            "D_exact": _frac_str(D_exact),
            "D_float": float(D_exact),
            "D_over_sqrt_n_interval": [f"{v_lo / SCALE:.15f}", f"{(v_lo + 1) / SCALE:.15f}"],
        }

    # Certified Zagier horocycle integral bounds hBounds(H, Y)
    zagier_out = None
    if zagier_Y is not None:
        Y = engine._require_int(zagier_Y, "zagier_Y", 1, 10**6)
        c_max = math.isqrt((H_val - 1) // Y) if H_val > Y else 0
        if c_max > 20_000:
            raise engine.ToolError("OUT_OF_RANGE", f"Zagier cusp bound c_max={c_max} exceeds 20000")
        _, _, _, phi_z = engine.arithmetic_sieve(max(c_max, 2))
        SCALE = 10**15
        lo = 0
        hi = 0
        K_cusps = 0
        for c in range(1, c_max + 1):
            k_val = (H_val - c * c * Y) * Y
            s_val = math.isqrt(k_val * SCALE * SCALE)
            den = c * H_val * Y
            num_c = 2 * phi_z[c]
            lo += (num_c * s_val) // den
            hi += (num_c * (s_val + 1) + den - 1) // den
            K_cusps += phi_z[c]
        zagier_out = {
            "H": H_val,
            "Y": Y,
            "max_c": c_max,
            "cusp_intervals_K": K_cusps,
            "h_interval": [f"{lo / SCALE:.15f}", f"{hi / SCALE:.15f}"],
        }

    return {
        "tool": "cayley_horocycle_disk",
        "standing": "exact_finite_computation (cayley_horocycle_disk_v0_1.html: exact Cayley map, Franel-Landau D(n), Zagier bounds)",
        "inputs": {"n": n, "H": H_val, "franel_n": franel_n, "zagier_Y": zagier_Y},
        "horocycle": {
            "Im_z": f"1/{H_val}",
            "cayley_center": [_frac_str(hc), "0"],
            "cayley_radius": _frac_str(hr),
            "crossed_max_q": qmax,
            "crossed_ford_count_per_period": crossed_fractions,
            "touches_q": touch_q,
            "coprime_two_square_reps": coprime_sq,
            "kisses_on_H_at_order_n": kisses_on_H,
        },
        "sample_kisses": sample_kisses,
        "franel_landau": franel_out,
        "zagier_horocycle": zagier_out,
    }


# ---------------------------------------------------------------------------
# Tool 11: fraction_link
# ---------------------------------------------------------------------------

def fraction_link(
    N: int = 720,
    Q: int = 7,
    selected: Any = "1/2",
) -> Dict[str, Any]:
    """Exact Fraction Link (fraction_link_v0_1.html): atom phase fractions F(N), Farey neighbors, Cayley boundary point, Ford kiss."""
    N = engine._require_int(N, "N", 2, engine.MAX_ORACLE_N)
    Q = engine._require_int(Q, "Q", 2, 30)
    sel = engine._parse_fraction(selected, "selected")
    if sel.numerator < 0 or sel.numerator > sel.denominator:
        raise engine.ToolError("OUT_OF_RANGE", "selected must lie in [0, 1]")

    facs = engine.factorize(N)
    # Exact atom phase content F = {reduced e/(a+1) : p^a || N, 1 <= e <= a}
    fmap: Dict[Tuple[int, int], List[Dict[str, int]]] = {}
    for p, a in facs:
        order_n = a + 1
        for e in range(1, a + 1):
            g = math.gcd(e, order_n)
            key = (e // g, order_n // g)
            fmap.setdefault(key, []).append({"p": p, "e": e, "n": order_n})
    atom_fracs = [
        {"fraction": f"{a}/{q}" if q != 1 else str(a), "a": a, "q": q, "sources": srcs}
        for (a, q), srcs in sorted(fmap.items(), key=lambda kv: kv[0][0] / kv[0][1])
    ]

    a_s, q_s = sel.numerator, sel.denominator
    # Exact rational Cayley boundary point cayleyPt(a, q) = ((a^2 - q^2)/(a^2 + q^2), -2aq/(a^2 + q^2))
    cx = Fraction(a_s * a_s - q_s * q_s, a_s * a_s + q_s * q_s)
    cy = Fraction(-2 * a_s * q_s, a_s * a_s + q_s * q_s)

    # The viewer searches up to max(Q, q_s). Solve c*q_s - a_s*s = det
    # by enumerating only the corresponding denominator residue class.
    max_denominator = max(Q, q_s)
    a_inverse = pow(a_s, -1, q_s)
    nbrs = []
    for det in (-1, 1):
        first = (-det * a_inverse) % q_s or q_s
        denominators = range(first, max_denominator + 1, q_s)
        # Left neighbors increase with denominator. Right neighbors decrease.
        for s in denominators if det == -1 else reversed(denominators):
            c = (a_s * s + det) // q_s
            if not 0 <= c <= s:
                continue
            m = q_s * q_s + s * s
            num = a_s * q_s + c * s
            # Exact midpoint identity from fraction_link_v0_1.html: num^2 + 1 == (a^2 + c^2) * m
            mid_ok = (num * num + 1) == ((a_s * a_s + c * c) * m)
            nbrs.append(
                {
                    "neighbor": engine._frac_str(Fraction(c, s)),
                    "det": det,
                    "kiss_x": engine._frac_str(Fraction(num, m)),
                    "kiss_y": engine._frac_str(Fraction(1, m)),
                    "midpoint_identity_ok": mid_ok,
                }
            )

    return {
        "tool": "fraction_link",
        "standing": "exact_finite_computation (fraction_link_v0_1.html)",
        "inputs": {"N": N, "Q": Q, "selected": engine._frac_str(sel)},
        "atom": {
            "N": N,
            "primes": [p for p, _ in facs],
            "exps": [a for _, a in facs],
            "cyclic_orders": [a + 1 for _, a in facs],
            "atom_fraction_count": len(atom_fracs),
            "atom_fractions": atom_fracs,
        },
        "selected_info": {
            "fraction": engine._frac_str(sel),
            "in_atom_F": (a_s, q_s) in fmap,
            "atom_sources": fmap.get((a_s, q_s), []),
            "cayley_boundary_exact": [engine._frac_str(cx), engine._frac_str(cy)],
            "cayley_on_unit_circle_exact": (cx * cx + cy * cy) == 1,
            "farey_neighbors_det1": nbrs,
        },
    }


# ---------------------------------------------------------------------------
# Tool 12: rosette_picker_automaton
# ---------------------------------------------------------------------------

def rosette_picker_automaton(
    W: Optional[int] = None,
    S: Optional[int] = None,
    M: Optional[int] = None,
    spiral_s: Optional[int] = None,
) -> Dict[str, Any]:
    """Exact Rosette Automaton (AutoEnt law & tick readout) + Rosette Picker (naive vs fair spiral BigInt law)."""
    if W is None and M is None:
        raise engine.ToolError("MISSING_ARGUMENT", "Supply W (for Rosette Automaton) and/or M (for Rosette Picker)")

    auto_out = None
    if W is not None:
        W = engine._require_int(W, "W", 2, MAX_AUTOMATON_W)
        # Exact AutoEnt.law(W): primes p <= W, a_p = floor(log_p(W))
        ps = [p for p in range(2, W + 1) if _is_prime(p)]
        rows = []
        H_exact_bits = 0.0
        state_count = 1
        period_L = 1
        for p in ps:
            a = 0
            pk = 1
            while pk * p <= W:
                pk *= p
                a += 1
            probs: List[Fraction] = []
            h_p = 0.0
            cur_pk = 1
            for _ in range(a):
                pr = Fraction(p - 1, cur_pk * p)
                probs.append(pr)
                h_p -= float(pr) * math.log2(float(pr))
                cur_pk *= p
            pr_top = Fraction(1, cur_pk)
            probs.append(pr_top)
            h_p -= float(pr_top) * math.log2(float(pr_top))
            H_exact_bits += h_p
            state_count *= (a + 1)
            period_L *= pk
            rows.append(
                {
                    "p": p,
                    "a_p": a,
                    "probs_exact": [_frac_str(pr) for pr in probs],
                    "H_p_bits": round(h_p, 9),
                }
            )

        tick_readout = None
        if S is not None:
            S_val = engine._require_int(S, "S", 1, MAX_AUTOMATON_S)
            # Contact sets at tick S: expo(n, s) = ((n-1)*s) mod (2n)
            plus_rings = []
            minus_rings = []
            for n in range(1, W + 1):
                e = ((n - 1) * S_val) % (2 * n)
                if e == 0:
                    plus_rings.append(n)
                elif e == n:
                    minus_rings.append(n)
            # Plug-in entropy over ticks 1..S
            counts: Dict[Tuple[int, ...], int] = {}
            for tick in range(1, S_val + 1):
                sig = tuple(min(sum(1 for j in range(1, r["a_p"] + 1) if tick % (r["p"] ** j) == 0), r["a_p"]) for r in rows)
                counts[sig] = counts.get(sig, 0) + 1
            h_plugin = -sum((c / S_val) * math.log2(c / S_val) for c in counts.values())
            tick_readout = {
                "S": S_val,
                "is_full_period_multiple": (S_val % period_L == 0),
                "distinct_states_seen": len(counts),
                "plugin_H_bits": round(h_plugin, 9),
                "abs_diff_from_law": abs(h_plugin - H_exact_bits),
                "tick_S_contacts_plus": plus_rings,
                "tick_S_contacts_minus": minus_rings,
            }

        auto_out = {
            "W": W,
            "period_L_lcm_1_to_W": str(period_L),
            "distinct_state_count": str(state_count),
            "law_H_W_bits": round(H_exact_bits, 9),
            "prime_rows": rows,
            "tick_readout": tick_readout,
        }

    picker_out = None
    if M is not None:
        M = engine._require_int(M, "M", 1, MAX_PICKER_M)
        # Exact tau(1..M)
        tau = [0] * (M + 1)
        for d in range(1, M + 1):
            for m in range(d, M + 1, d):
                tau[m] += 1

        # Exact naive marginal P_naive(n) = (1/M) * sum_{k*n <= M} 1/tau(k*n)
        p_naive = [Fraction(0, 1)] * (M + 1)
        for n in range(1, M + 1):
            s_acc = Fraction(0, 1)
            for mult in range(n, M + 1, n):
                s_acc += Fraction(1, tau[mult])
            p_naive[n] = s_acc / M

        # Exact halving theorem check on primes p in [2, 3, 5, 7] <= M: E_naive[v_p] == (1/2) * E_uniform[v_p]
        halving_checks = []
        for p in [2, 3, 5, 7]:
            if p > M:
                continue
            # E_uniform[v_p] = (1/M) * sum_{k>=1} floor(M/p^k)
            sum_vp = 0
            pk = p
            while pk <= M:
                sum_vp += M // pk
                pk *= p
            mean_unif = Fraction(sum_vp, M)
            mean_naive = Fraction(0, 1)
            for n in range(1, M + 1):
                vp_n = 0
                t = n
                while t % p == 0:
                    t //= p
                    vp_n += 1
                if vp_n:
                    mean_naive += vp_n * p_naive[n]
            halving_checks.append(
                {
                    "p": p,
                    "E_uniform_vp": _frac_str(mean_unif),
                    "E_naive_vp": _frac_str(mean_naive),
                    "exact_half_holds": mean_naive * 2 == mean_unif,
                }
            )

        # Verify fair spiral-first law marginal == 1/M identically using exact Fractions
        p_fair = [Fraction(0, 1)] * (M + 1)
        for n1 in range(1, M + 1):
            q_n1 = M // n1
            for k in range(1, q_n1 + 1):
                s = k * n1
                # Stage 1 probability of landing on (n1, k) is (1/M) * (1/q_n1)
                p_stage1 = Fraction(1, M * q_n1)
                ds = engine.divisors_from_factors(engine.factorize(s))
                ws = [Fraction(1, M // d) for d in ds]
                W_tot = sum(ws)
                for d, wd in zip(ds, ws):
                    p_fair[d] += p_stage1 * (wd / W_tot)
        fair_is_exact_uniform = all(p_fair[n] == Fraction(1, M) for n in range(1, M + 1))

        spiral_detail = None
        if spiral_s is not None:
            s_val = engine._require_int(spiral_s, "spiral_s", 1, M)
            ds = engine.divisors_from_factors(engine.factorize(s_val))
            qs = [M // d for d in ds]
            Ls = 1
            for qd in qs:
                Ls = (Ls * qd) // math.gcd(Ls, qd)
            ws_int = [Ls // qd for qd in qs]
            Ws = sum(ws_int)
            spiral_detail = {
                "s": s_val,
                "divisors": ds,
                "q_d_floor_M_over_d": qs,
                "L_s_lcm": str(Ls),
                "weights_int": [str(w) for w in ws_int],
                "W_s_sum": str(Ws),
                "fair_probs_exact": [_frac_str(Fraction(w, Ws)) for w in ws_int],
                "naive_prob_each": _frac_str(Fraction(1, len(ds))),
            }

        picker_out = {
            "M": M,
            "naive_sum_is_one": sum(p_naive[1:]) == 1,
            "fair_marginal_exact_uniform_1_over_M": fair_is_exact_uniform,
            "halving_checks": halving_checks,
            "naive_marginals_first12": [_frac_str(p_naive[n]) for n in range(1, min(M, 12) + 1)],
            "spiral_detail": spiral_detail,
        }

    return {
        "tool": "rosette_picker_automaton",
        "standing": "exact_finite_computation (fvlt_rosette_automaton_v0_1_3 AutoEnt; fvlt_rosette_picker_v0_2_16 exact BigInt law)",
        "automaton": auto_out,
        "picker": picker_out,
    }


# ---------------------------------------------------------------------------
# Tool 13: atom_coxeter_walk
# ---------------------------------------------------------------------------

def _ca_stream(rule: int, T: int) -> Tuple[List[int], List[int]]:
    """Exact Boolean CA centre-pair stream (Rule 30 or Rule 150), matching walk_div30030 & curvature_pen."""
    W = 2 * T + 5
    mid = T + 2
    a = [0] * W
    a[mid] = 1
    s: List[int] = []
    tooth: List[int] = []
    for t in range(T):
        q, r = a[mid], a[mid + 1]
        s.append(-1 if (q ^ r) else 1)
        tooth.append(q & r)
        b = [0] * W
        lo = max(1, mid - t - 3)
        hi = min(W - 2, mid + t + 3)
        if rule == 150:
            for i in range(lo, hi + 1):
                b[i] = a[i - 1] ^ a[i] ^ a[i + 1]
        else:
            for i in range(lo, hi + 1):
                b[i] = a[i - 1] ^ (a[i] | a[i + 1])
        a = b
    return s, tooth


def _comm_w(w: int, i: int, j: int) -> bool:
    d = (i - j) % w
    return d == 1 or d == w - 1


def _wmul_lex(w: int, word: bytes, x: int) -> bytes:
    """Right-multiply a lexicographically least reduced word by generator x."""
    suffix = 0
    for j in range(len(word) - 1, -1, -1):
        if word[j] == x:
            # This occurrence commutes with all later letters. Deleting it
            # removes no ordering constraint between the remaining letters.
            return word[:j] + word[j + 1 :]
        if not _comm_w(w, word[j], x):
            suffix = j + 1
            break
    # The last noncommuting letter fixes the prefix. In the commuting suffix,
    # the greedy lexicographic order inserts x before the first larger letter.
    while suffix < len(word) and word[suffix] < x:
        suffix += 1
    return word[:suffix] + bytes((x,)) + word[suffix:]


def atom_coxeter_walk(
    N: int = 30030,
    steps: int = 512,
    stream: str = "rule30",
    custom_signs: Optional[List[int]] = None,
) -> Dict[str, Any]:
    """Exact skin rotation-system pen walk and right-angled Coxeter group W_w lift (walk_div30030_v0_8_2.html)."""
    N = engine._require_int(N, "N", 6, engine.MAX_ORACLE_N)
    steps = engine._require_int(steps, "steps", 1, MAX_WALK_STEPS)
    facs = engine.factorize(N)
    primes = [p for p, _ in facs]
    prof = [a for _, a in facs]
    w = len(prof)
    if w < 3:
        raise engine.ToolError("OUT_OF_RANGE", f"atom_coxeter_walk requires omega(N) >= 3 distinct primes (got N={N}, omega={w})")
    if w > 8:
        raise engine.ToolError("OUT_OF_RANGE", f"atom_coxeter_walk supports omega(N) <= 8 (got {w})")

    if custom_signs is not None:
        if not isinstance(custom_signs, list) or len(custom_signs) < steps:
            raise engine.ToolError("INVALID_ARGUMENT", "custom_signs must be a list of +1/-1 of length >= steps")
        signs = [1 if int(v) > 0 else -1 for v in custom_signs[:steps]]
        stream_label = "custom"
    else:
        if stream == "rule30":
            signs, _ = _ca_stream(30, steps)
        elif stream == "rule150":
            signs, _ = _ca_stream(150, steps)
        else:
            raise engine.ToolError("INVALID_ARGUMENT", "stream must be 'rule30' or 'rule150'")
        stream_label = stream

    # Exact skinP(prof) from walk_div30030_v0_8_2.html (L178-190)
    idx: Dict[Tuple[int, ...], int] = {}
    verts: List[Tuple[int, ...]] = []

    def vid(e: Tuple[int, ...]) -> int:
        if e not in idx:
            idx[e] = len(verts)
            verts.append(e)
        return idx[e]

    faces: List[List[int]] = []
    for i in range(w):
        j = (i + 1) % w
        for v in range(1 << w):
            if ((v >> i) & 1) or ((v >> j) & 1):
                continue
            base = [prof[k] * ((v >> k) & 1) for k in range(w)]
            odd = bin(v).count("1") & 1
            for x in range(prof[i]):
                for y in range(prof[j]):
                    def P(dx: int, dy: int) -> int:
                        e = list(base)
                        e[i] = x + dx
                        e[j] = y + dy
                        return vid(tuple(e))
                    cyc = [P(0, 0), P(1, 0), P(1, 1), P(0, 1)]
                    if odd:
                        cyc.reverse()
                    faces.append(cyc)

    succ: List[Dict[int, int]] = [{} for _ in range(len(verts))]
    for f in faces:
        for i in range(4):
            succ[f[i]][f[(i + 1) % 4]] = f[(i + 3) % 4]
    rot: List[List[int]] = []
    for m_dict in succ:
        nb = list(m_dict.keys())
        cyc = [nb[0]]
        while True:
            nxt = m_dict[cyc[-1]]
            if nxt == cyc[0]:
                break
            cyc.append(nxt)
        rot.append(cyc)

    # Exact penWalk(rot, start=0..0, back=e_0=1, c=-1)
    z0 = tuple([0] * w)
    b0_list = [0] * w
    b0_list[0] = 1
    b0 = tuple(b0_list)
    cur_v = vid(z0)
    prev_v = vid(b0)
    path = [cur_v]
    for t in range(steps):
        r = rot[cur_v]
        d = len(r)
        k = r.index(prev_v)
        nxt = r[(k - signs[t]) % d]
        prev_v = cur_v
        cur_v = nxt
        path.append(cur_v)

    # Exact right-angled Coxeter lift W_w: g changes by r_d when corner bit of seat d changes
    # The key stores the canonical word as generator bytes and the vertex as an exponent tuple.
    single_flip = True
    word = b""
    max_wlen = 0
    k0 = (word, verts[path[0]])
    skin_seen = {path[0]}
    lift_seen = {k0}
    skin_returns = 0
    lift_returns = 0
    revisits_loop = 0
    revisits_fold = 0

    for t in range(steps):
        a_e = verts[path[t]]
        b_e = verts[path[t + 1]]
        diffs = [k for k in range(w) if a_e[k] != b_e[k]]
        if len(diffs) != 1 or abs(b_e[diffs[0]] - a_e[diffs[0]]) != 1:
            single_flip = False
        d_seat = diffs[0]
        if (a_e[d_seat] == prof[d_seat]) != (b_e[d_seat] == prof[d_seat]):
            word = _wmul_lex(w, word, d_seat)
        if len(word) > max_wlen:
            max_wlen = len(word)
        key = (word, b_e)
        v_nxt = path[t + 1]
        if v_nxt == path[0]:
            skin_returns += 1
        if key == k0:
            lift_returns += 1
        if v_nxt in skin_seen:
            if key in lift_seen:
                revisits_loop += 1
            else:
                revisits_fold += 1
        skin_seen.add(v_nxt)
        lift_seen.add(key)

    geom_regime = "CAT(+1)_sphere_{3,4}" if w == 3 else ("CAT(0)_flat_{4,4}" if w == 4 else f"CAT(-1)_hyperbolic_{{{w},4}}")
    labels_first20 = [math.prod(primes[k] ** verts[v][k] for k in range(w)) for v in path[:21]]

    return {
        "tool": "atom_coxeter_walk",
        "standing": "exact_finite_computation (walk_div30030_v0_8_2.html exact skinP, penWalk, and W_w Coxeter lift)",
        "inputs": {"N": N, "steps": steps, "stream": stream_label},
        "atom": {"primes": primes, "profile": prof, "w": w, "V_skin": len(verts), "F_squares": len(faces), "geometry_regime": geom_regime},
        "walk_invariants": {
            "single_flip": single_flip,
            "distinct_skin": len(skin_seen),
            "distinct_lift": len(lift_seen),
            "skin_returns_to_start": skin_returns,
            "lift_returns_to_start": lift_returns,
            "revisits_true_loop": revisits_loop,
            "revisits_folded": revisits_fold,
            "final_word_len": len(word),
            "max_word_len": max_wlen,
            "final_lexnf": ".".join(str(x) for x in word),
        },
        "path_labels_first20": labels_first20,
    }


# ---------------------------------------------------------------------------
# Tool 14: curvature_sphere_pen
# ---------------------------------------------------------------------------

def _cross3(u: Tuple[float, float, float], v: Tuple[float, float, float]) -> Tuple[float, float, float]:
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def _pen_step_s2(
    x: Tuple[float, float, float],
    v: Tuple[float, float, float],
    sgn: int,
    ca: float,
    sa: float,
    theta: float,
) -> Tuple[Tuple[float, float, float], Tuple[float, float, float]]:
    th = sgn * theta
    ct, st = math.cos(th), math.sin(th)
    w = _cross3(x, v)
    u = (ct * v[0] + st * w[0], ct * v[1] + st * w[1], ct * v[2] + st * w[2])
    nx = (ca * x[0] + sa * u[0], ca * x[1] + sa * u[1], ca * x[2] + sa * u[2])
    nv = (-sa * x[0] + ca * u[0], -sa * x[1] + ca * u[1], -sa * x[2] + ca * u[2])
    nn = math.sqrt(nx[0] * nx[0] + nx[1] * nx[1] + nx[2] * nx[2])
    nx = (nx[0] / nn, nx[1] / nn, nx[2] / nn)
    dot = nv[0] * nx[0] + nv[1] * nx[1] + nv[2] * nx[2]
    nv = (nv[0] - dot * nx[0], nv[1] - dot * nx[1], nv[2] - dot * nx[2])
    nm = math.sqrt(nv[0] * nv[0] + nv[1] * nv[1] + nv[2] * nv[2])
    nv = (nv[0] / nm, nv[1] / nm, nv[2] / nm)
    return nx, nv


def _build_sphere_machine(ca: float, theta: float, cap: int = 2000) -> Dict[str, Any]:
    sa = math.sqrt(max(0.0, 1.0 - ca * ca))
    tol = 1e-6
    verts: List[Tuple[float, float, float]] = []
    states: List[Dict[str, Any]] = []
    by_vi: Dict[int, List[int]] = {}

    def near(a: Tuple[float, float, float], b: Tuple[float, float, float]) -> bool:
        return abs(a[0] - b[0]) < tol and abs(a[1] - b[1]) < tol and abs(a[2] - b[2]) < tol

    def v_index(p: Tuple[float, float, float]) -> int:
        for i, q in enumerate(verts):
            if near(q, p):
                return i
        verts.append(p)
        return len(verts) - 1

    def s_index(x: Tuple[float, float, float], v: Tuple[float, float, float]) -> int:
        vi = v_index(x)
        lst = by_vi.setdefault(vi, [])
        for si in lst:
            if near(states[si]["v"], v):
                return si
        si = len(states)
        states.append({"vi": vi, "x": verts[vi], "v": v, "next": [-1, -1]})
        lst.append(si)
        return si

    s_index((0.0, 0.0, 1.0), (1.0, 0.0, 0.0))
    i = 0
    while i < len(states):
        if len(states) > cap:
            return {"finite": False, "verts": verts, "states": states, "edges": []}
        for k, sgn in ((0, 1), (1, -1)):
            nx, nv = _pen_step_s2(states[i]["x"], states[i]["v"], sgn, ca, sa, theta)
            states[i]["next"][k] = s_index(nx, nv)
        i += 1
    cos_half_arc = math.sqrt((1.0 + ca) / 2.0)
    sin_half_arc = math.sqrt((1.0 - ca) / 2.0)
    edges: List[Tuple[float, float, float]] = []
    for st in states:
        # The incoming geodesic midpoint is shared by both directions of an edge.
        # It distinguishes the different semicircles joining antipodal hosohedron vertices.
        x, y, z = st["x"]
        vx, vy, vz = st["v"]
        midpoint = (
            cos_half_arc * x - sin_half_arc * vx,
            cos_half_arc * y - sin_half_arc * vy,
            cos_half_arc * z - sin_half_arc * vz,
        )
        edge = next((i for i, known in enumerate(edges) if near(known, midpoint)), len(edges))
        if edge == len(edges):
            edges.append(midpoint)
        st["incoming_edge"] = edge
    return {"finite": True, "verts": verts, "states": states, "edges": edges}


def curvature_sphere_pen(
    p: int = 5,
    q: int = 3,
    steps: int = 200,
    stream: str = "rule30",
    custom_signs: Optional[List[int]] = None,
) -> Dict[str, Any]:
    """Exact {p,q} curvature turtle across S^2 (CAT(+1)), R^2 (CAT(0) Gaussian/Eisenstein), and H^2 (CAT(-1) SU(1,1))."""
    p = engine._require_int(p, "p", 2, 24)
    q = engine._require_int(q, "q", 3, 24)
    steps = engine._require_int(steps, "steps", 1, MAX_CURV_STEPS)

    if custom_signs is not None:
        if not isinstance(custom_signs, list) or len(custom_signs) < steps:
            raise engine.ToolError("INVALID_ARGUMENT", "custom_signs must be a list of +1/-1 of length >= steps")
        signs = [1 if int(v) > 0 else -1 for v in custom_signs[:steps]]
        tooth = [0] * steps
        stream_label = "custom"
    elif stream == "rule30":
        signs, tooth = _ca_stream(30, steps)
        stream_label = "rule30"
    elif stream == "rule150":
        signs, tooth = _ca_stream(150, steps)
        stream_label = "rule150"
    elif stream == "icosian":
        word = "LLLRRRLRLRLLLRRRLRLR"
        signs = [1 if word[t % 20] == "L" else -1 for t in range(steps)]
        tooth = [0] * steps
        stream_label = "icosian"
    else:
        raise engine.ToolError("INVALID_ARGUMENT", "stream must be one of: rule30, rule150, icosian")

    curv_int = 2 * (p + q) - p * q
    curv_sign = 1 if curv_int > 0 else (0 if curv_int == 0 else -1)
    r_val = math.cos(math.pi / p) / math.sin(math.pi / q)
    theta = math.pi * (q - 2) / q

    geometry: Dict[str, Any] = {
        "p": p,
        "q": q,
        "curvature_discriminant_2p_plus_2q_minus_pq": curv_int,
        "curvature_sign": curv_sign,
        "regime": "CAT(+1)_sphere" if curv_sign > 0 else ("CAT(0)_plane" if curv_sign == 0 else "CAT(-1)_hyperbolic"),
        "ratio_cos_pi_p_over_sin_pi_q": round(r_val, 12),
        "turn_angle_rad": round(theta, 12),
        "turn_fraction_of_full_turn": _frac_str(Fraction(q - 2, 2 * q)),
    }

    result: Dict[str, Any]
    if curv_sign > 0:
        # Sphere S^2: cos(l/2) = r => cos(l) = 2*r^2 - 1
        ca = 2.0 * r_val * r_val - 1.0
        M = _build_sphere_machine(ca, theta)
        if not M["finite"]:
            raise engine.ToolError("INTERNAL_ERROR", f"Sphere flag machine for {{{p},{q}}} exceeded state cap")
        st = 0
        vs = [M["states"][0]["vi"]]
        es = set()
        seen_v = {vs[0]}
        t_all_v = 0 if len(M["verts"]) == 1 else -1
        t_all_e = -1
        for t in range(steps):
            st = M["states"][st]["next"][0 if signs[t] > 0 else 1]
            b = M["states"][st]["vi"]
            vs.append(b)
            seen_v.add(b)
            es.add(M["states"][st]["incoming_edge"])
            if t_all_v < 0 and len(seen_v) >= len(M["verts"]):
                t_all_v = t + 1
            if t_all_e < 0 and len(es) >= len(M["edges"]):
                t_all_e = t + 1
        hamilton_20 = (
            (len(M["verts"]) == 20)
            and (steps >= 20)
            and (len(set(vs[:20])) == 20)
            and (vs[20] == vs[0])
        )
        result = {
            "cos_edge_arc": round(ca, 12),
            "solid_V": len(M["verts"]),
            "solid_E": len(M["edges"]),
            "flag_states": len(M["states"]),
            "distinct_vertices_visited": len(seen_v),
            "distinct_edges_visited": len(es),
            "cover_time_all_vertices": t_all_v,
            "cover_time_all_edges": t_all_e,
            "hamiltonian_20_cycle_ok": hamilton_20 if len(M["verts"]) == 20 else None,
            "final_vertex_index": vs[-1],
            "returned_to_start": vs[-1] == vs[0],
        }
    elif curv_sign == 0:
        # Exact Gaussian (q=4) or Eisenstein (q=3,6) integer lattice walk (rule30_curvature_pen_v0_3_5.html L301-312)
        Z6 = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
        Z4 = [(1, 0), (0, 1), (-1, 0), (0, -1)]

        def unit_edge(hv: int) -> Tuple[int, int]:
            hv = hv % (2 * q)
            if q == 3:
                return Z6[hv]
            if q == 6:
                return Z6[(hv // 2) % 6]
            return Z4[(hv // 2) % 4]

        h = 0
        ax, ay = 0, 0
        seen_v = {(0, 0)}
        seen_e = set()
        max_r2 = 0.0
        for sg in signs:
            h += (q - 2) if sg > 0 else -(q - 2)
            ux, uy = unit_edge(h)
            nx, ny = ax + ux, ay + uy
            e_key = ((ax, ay), (nx, ny)) if (ax, ay) < (nx, ny) else ((nx, ny), (ax, ay))
            seen_e.add(e_key)
            ax, ay = nx, ny
            seen_v.add((ax, ay))
            # Exact squared Euclidean norm in Z[i] (q=4) or Z[omega] (q=3,6: a^2 - ab + b^2)
            r2 = float(ax * ax + ay * ay) if q == 4 else float(ax * ax - ax * ay + ay * ay)
            if r2 > max_r2:
                max_r2 = r2
        final_r2 = (ax * ax + ay * ay) if q == 4 else (ax * ax - ax * ay + ay * ay)
        result = {
            "exact_ring": "Z[i]" if q == 4 else "Z[zeta_3]",
            "final_lattice_coord": [ax, ay],
            "final_squared_distance_exact": final_r2,
            "final_distance": round(math.sqrt(final_r2), 12),
            "max_distance": round(math.sqrt(max_r2), 12),
            "distinct_vertices_visited": len(seen_v),
            "distinct_edges_visited": len(seen_e),
            "returned_to_start": (ax == 0 and ay == 0),
        }
    else:
        # Hyperbolic H^2: SU(1,1) turtle on the Poincare disk (rule30_curvature_pen_v0_3_5.html L325-343)
        L_edge = 2.0 * math.acosh(r_val)

        def su_mul(g: Tuple[complex, complex], h_el: Tuple[complex, complex]) -> Tuple[complex, complex]:
            ga, gb = g
            ha, hb = h_el
            return (ga * ha + gb * hb.conjugate(), ga * hb + gb * ha.conjugate())

        RL = (cmath.exp(0.5j * theta), 0j)
        RR = (cmath.exp(-0.5j * theta), 0j)
        TE = (complex(math.cosh(L_edge / 2.0), 0.0), complex(math.sinh(L_edge / 2.0), 0.0))

        g = (1.0 + 0j, 0j)
        log_s = 0.0
        max_d = 0.0
        last_d = 0.0
        for sg in signs:
            g = su_mul(su_mul(g, RL if sg > 0 else RR), TE)
            m_norm = max(abs(g[0]), abs(g[1]))
            if m_norm > 1e100:
                g = (g[0] / m_norm, g[1] / m_norm)
                log_s += math.log(m_norm)
            am = abs(g[0])
            d_hyp = 2.0 * math.acosh(max(1.0, am)) if (log_s == 0.0 and am < 1e8) else 2.0 * (math.log(am) + log_s + math.log(2.0))
            last_d = d_hyp
            if d_hyp > max_d:
                max_d = d_hyp
        # Final Poincare disk point z = b / conj(a) = (b * a) / |a|^2? Wait: rule30_curvature_pen L330:
        # point(g) = (g.b * g.a) / |g.a|^2 = g.b / conj(g.a) = act(g, 0) = b / conj(a)!
        z_end = g[1] / g[0].conjugate()
        result = {
            "hyperbolic_edge_length_L": round(L_edge, 12),
            "final_hyperbolic_distance": round(last_d, 12),
            "max_hyperbolic_distance": round(max_d, 12),
            "drift_rate_d_over_steps": round(last_d / steps, 12),
            "final_poincare_disk_z": {"re": round(z_end.real, 12), "im": round(z_end.imag, 12), "abs": round(abs(z_end), 12)},
        }

    return {
        "tool": "curvature_sphere_pen",
        "standing": "exact_finite_computation (rule30_curvature_pen_v0_3_5.html & rule30_squeeze_sphere_pen_v0_1_15.html)",
        "inputs": {"p": p, "q": q, "steps": steps, "stream": stream_label},
        "stream_summary": {
            "plus_count": sum(1 for v in signs if v > 0),
            "minus_count": sum(1 for v in signs if v < 0),
            "tooth_count_q_and_r": sum(tooth),
        },
        "geometry": geometry,
        "walk": result,
    }
