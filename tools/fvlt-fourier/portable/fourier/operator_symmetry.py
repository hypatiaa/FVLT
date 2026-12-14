"""Compare conductor energy before and after one operator on a finite signal."""

from fractions import Fraction
from math import gcd, lcm

from engine import _require_int, divisors_from_factors, factorize
from transfer import gaussian_scalar_reader, invalid


MAX_PERIOD = 4096
MAX_ADDRESS = 10**32 - 1
WALK_FIELDS = {"N", "steps", "tilt", "conductor", "s", "t1", "t2", "n6", "alpha_amp", "phi1", "phi3"}
OPERATIONS = ("shift", "mirror", "scale", "tilt", "unit")


def _samples(raw, scalar):
    if not isinstance(raw, list) or not 1 <= len(raw) <= MAX_PERIOD:
        invalid(f"signal requires one complete period of 1 through {MAX_PERIOD} samples")
    samples = []
    for x in raw:
        if isinstance(x, list):
            if len(x) != 2:
                invalid("A complex sample requires [real, imaginary]")
            a, b = x
        else:
            a, b = x, 0
        samples.append((scalar(a), scalar(b)))
    return samples


def _transform(samples, operation, parameter):
    n = len(samples)
    if operation == "shift":
        offset = parameter % n
        return samples[-offset:] + samples[:-offset]
    if operation == "mirror":
        return [(-re, im) for re, im in samples]
    if operation == "scale":
        return [(parameter*re, parameter*im) for re, im in samples]
    if operation == "unit":
        if gcd(parameter, n) != 1:
            invalid("unit must be coprime to the period")
        changed = samples.copy()
        for t, z in enumerate(samples, 1):
            changed[(parameter*t - 1) % n] = z
        return changed

    if parameter < 0 and n > 128:
        invalid("Negative tilt supports at most 128 samples")
    changed = []
    for t, (re, im) in enumerate(samples, 1):
        weight = Fraction(t)**parameter
        changed.append((weight*re, weight*im))
    return changed


def _energies(samples):
    """Fold the one-based samples, then apply c_q(t)=sum_{d|gcd(q,t)} d*mu(q/d)."""
    n = len(samples)
    divisors = divisors_from_factors(factorize(n))
    # A common denominator makes the per-residue accumulations integer-only.
    denominator = 1
    for a, b in samples:
        denominator = lcm(denominator, a.denominator, b.denominator)
    integral = [(a.numerator*(denominator//a.denominator), b.numerator*(denominator//b.denominator))
                for a, b in samples]
    normalization = (n*denominator)**2
    zero_sums, folded_power, mu = {}, {}, {}
    for d in divisors:
        real = [0]*d
        imag = [0]*d
        for t, (a, b) in enumerate(integral, 1):
            residue = t % d
            real[residue] += a
            imag[residue] += b
        zero_sums[d] = real[0], imag[0]
        folded_power[d] = sum(a*a + b*b for a, b in zip(real, imag))
        factors = factorize(d)
        mu[d] = 0 if any(e > 1 for _, e in factors) else (-1)**len(factors)

    result = {}
    for q in divisors:
        # The same Ramanujan sum at a sample difference gives the full-sector kernel.
        weights = [(d, d*mu[q//d]) for d in divisors if q % d == 0]
        phi = sum(w for _, w in weights)
        full = sum(w*folded_power[d] for d, w in weights)
        a, b = (sum(w*zero_sums[d][axis] for d, w in weights) for axis in (0,1))
        result[str(q)] = {"full": str(Fraction(full, normalization)),
                          "line": str(Fraction(a*a+b*b, normalization*phi))}
    return result


def operator_symmetry(mode, **arguments):
    if mode == "walk":
        if "N" not in arguments or set(arguments) - WALK_FIELDS:
            invalid("Walk mode requires N and accepts only walk controls")
        from walk_symmetry import walk_report
        return walk_report(**arguments)
    if mode != "signal":
        invalid("mode must be signal or walk")
    op = arguments.get("operation")
    if op not in OPERATIONS:
        invalid("Signal mode requires operation shift, mirror, scale, tilt, or unit")
    expected = {"signal", "operation"}
    if op != "mirror":
        expected.add(op)
    if set(arguments) != expected:
        invalid("Supply signal, operation, and only the parameter for that operation")

    scalar = gaussian_scalar_reader()
    samples = _samples(arguments["signal"], scalar)
    parameter = arguments.get(op)
    if op in ("shift", "unit"):
        _require_int(parameter, op, -MAX_ADDRESS, MAX_ADDRESS)
    elif op == "scale":
        parameter = scalar(parameter)
    elif op == "tilt":
        _require_int(parameter, op, -8, 8)
    transformed = _transform(samples, op, parameter)
    return dict(kind="operator_symmetry", mode=mode, operation=op,
                parameter=str(parameter) if op == "scale" else parameter,
                period=len(samples), sample_origin=1, units="mean square",
                standing="Exact Gaussian-rational comparison over one complete period",
                before=_energies(samples), after=_energies(transformed))
