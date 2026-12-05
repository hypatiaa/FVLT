"""Fixed Sage computation; stdin and stdout carry one JSON document each."""
import json
import sys
from fractions import Fraction

from sage.all import ComplexField, DirichletGroup, QQ, RealField, moebius
from sage.version import version as sage_version


def parts(z):
    return {"re": str(z.real()), "im": str(z.imag())}


def evaluate(req):
    bits = req["precision_bits"]
    field = ComplexField(bits)
    sigma = QQ(Fraction(req["s_re"]))
    s = field(sigma, QQ(Fraction(req["s_im"])))
    chi = DirichletGroup(4, QQ).gen()
    l_value = field(chi.lfunction(prec=bits, algorithm="pari")(s))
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
    residues = [int(chi(r)) for r in range(4)]
    for n, mu in enumerate(moebius.range(1, max_n + 1), start=1):
        coeff = int(mu) * residues[n % 4]
        if coeff:
            mertens += coeff
            partial += coeff * field(n) ** (-s)
        if n in checkpoints:
            prefix[n] = mertens
        if n in wanted:
            row = {"X": n, "M_chi": mertens, "M_chi_half": prefix[n // 2],
                   "betaMertensIncrement": mertens - prefix[n // 2],
                   "weighted_mobius_sum": parts(partial),
                   "product_defect_abs": str(abs(1 - l_value * partial))}
            if absolute:
                # The analytic bound is exact as a formula. This field evaluates it numerically.
                row["reciprocal_error_abs"] = str(abs(partial - reciprocal))
                delta = sigma - 1
                row["tail_bound_approx"] = str(RealField(bits)(n) ** (-delta) / delta)
            rows[n] = row
    return {"character": "chi4", "conductor": 4, "values_mod_4": residues,
            "s": {"re": req["s_re"], "im": req["s_im"]}, "precision_bits": bits,
            "backend": "Sage " + sage_version + " / PARI", "L": parts(l_value),
            "reciprocal_L": parts(reciprocal) if absolute else None,
            "comparison": "absolutely_convergent" if absolute else "finite_diagnostic",
            "tail_bound_formula": "X^(1-Re(s))/(Re(s)-1)" if absolute else None,
            "rows": [rows[n] for n in cutoffs]}


if __name__ == "__main__":
    print(json.dumps(evaluate(json.load(sys.stdin))))
