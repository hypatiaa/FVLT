"""Fixed Sage computation; stdin and stdout carry one JSON document each."""
import json
import sys
from fractions import Fraction

from sage.all import ComplexField, DirichletGroup, QQ, RealField, RealIntervalField, moebius
from sage.version import version as sage_version


def parts(z):
    return {"re": str(z.real()), "im": str(z.imag())}


def decimal_interval(interval, places):
    """Round exact dyadic interval endpoints outward onto a decimal grid."""
    scale = 10 ** places
    lo = (interval.lower().exact_rational() * scale).floor()
    hi = (interval.upper().exact_rational() * scale).ceil()

    def format_scaled(v):
        whole, frac = divmod(abs(int(v)), scale)
        return ("-" if v < 0 else "") + f"{whole}.{frac:0{places}d}"

    return [format_scaled(lo), format_scaled(hi)]


def smoothed_principal(scales, bits):
    ring = RealIntervalField(bits + 32)
    digits = bits * 30103 // 100000 + 4
    mu = moebius.range(1, 48 * max(scales) + 1)
    rows = {}
    for x in sorted(set(scales)):
        n_max = 48 * x
        ratio = (-ring(1) / x).exp()
        value = ring(0)
        # Horner gives sum_{n=1}^N a_n r^n including the final factor r.
        for n in range(n_max, 0, -1):
            value = ratio * (value + (mu[n - 1] if n % 3 else 0))
        tail = ratio ** (n_max + 1) / (1 - ratio)
        full = value + ring(-tail.upper(), tail.upper())
        rows[x] = {"X": x, "N": n_max, "finite_prefix_interval": decimal_interval(value, digits),
                   "geometric_tail_upper": decimal_interval(tail, digits)[1],
                   "W_interval": decimal_interval(full, digits)}
    return {"tail_formula": "exp(-(N+1)/X)/(1-exp(-1/X))",
            "rounding": "outward-rounded MPFI prefix and tail; decimal endpoints rounded outward",
            "rows": [rows[x] for x in scales]}


def evaluate(req):
    bits = req["precision_bits"]
    field = ComplexField(bits)
    sigma = QQ(Fraction(req["s_re"]))
    tau = QQ(Fraction(req["s_im"]))
    s = field(sigma, tau)
    character = req.get("character", "chi4")
    pole = character == "principal3" and sigma == 1 and tau == 0
    if character == "principal3":
        residues = [0, 1, 1]
        l_value = None
        if not pole:
            # Guard cancellation in the missing Euler factor near 0 and in s-1 near the pole.
            distances = [max(abs(sigma - x), abs(tau)) for x in (0, 1)]
            guard = max([0] + [v.denominator().nbits() - v.numerator().nbits() for v in distances if v])
            z = ComplexField(bits + guard + 16)(sigma, tau)
            l_value = field((1 - 3 ** (-z)) * z.zeta())
        metadata = {"character": character, "modulus": 3, "conductor": 1, "values_mod_3": residues,
                    "L_status": "simple_pole" if pole else "finite", "pole_at_one_residue": "2/3"}
    elif character == "chi4":
        chi = DirichletGroup(4, QQ).gen()
        residues = [int(chi(r)) for r in range(4)]
        l_value = field(chi.lfunction(prec=bits, algorithm="pari")(s))
        metadata = {"character": character, "conductor": 4, "values_mod_4": residues}
    else:
        raise ValueError("unknown Dirichlet character")
    absolute = sigma > 1
    reciprocal = 1 / l_value if absolute else None
    cutoffs = req["cutoffs"]
    wanted = set(cutoffs)
    checkpoints = wanted | {n // 2 for n in wanted}
    prefix = {0: 0}
    rows = {}
    mertens = 0
    partial = field(0)
    max_n = max(wanted)
    for n, mu in enumerate(moebius.range(1, max_n + 1), start=1):
        coeff = int(mu) * residues[n % len(residues)]
        if coeff:
            mertens += coeff
            partial += coeff * field(n) ** (-s)
        if n in checkpoints:
            prefix[n] = mertens
        if n in wanted:
            row = {"X": n, "M_chi": mertens, "M_chi_half": prefix[n // 2],
                   "weighted_mobius_sum": parts(partial),
                   "product_defect_abs": None if pole else str(abs(1 - l_value * partial))}
            if character == "principal3":
                row["coprime_six_band_V"] = mertens
                row["dyadic_increment"] = mertens - prefix[n // 2]
            else:
                row["betaMertensIncrement"] = mertens - prefix[n // 2]
            if absolute:
                # The analytic bound is exact as a formula. This field evaluates it numerically.
                row["reciprocal_error_abs"] = str(abs(partial - reciprocal))
                delta = sigma - 1
                row["tail_bound_approx"] = str(RealField(bits)(n) ** (-delta) / delta)
            rows[n] = row
    if "smooth_scales" in req:
        if character != "principal3":
            raise ValueError("smoothing requires principal3")
        metadata["smoothed"] = smoothed_principal(req["smooth_scales"], bits)
    return {**metadata,
            "s": {"re": req["s_re"], "im": req["s_im"]}, "precision_bits": bits,
            "backend": "Sage " + sage_version + " / PARI", "L": None if pole else parts(l_value),
            "reciprocal_L": parts(reciprocal) if absolute else None,
            "comparison": "absolutely_convergent" if absolute else "finite_diagnostic",
            "tail_bound_formula": "X^(1-Re(s))/(Re(s)-1)" if absolute else None,
            "rows": [rows[n] for n in cutoffs]}


if __name__ == "__main__":
    print(json.dumps(evaluate(json.load(sys.stdin))))
