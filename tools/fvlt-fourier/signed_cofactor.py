"""Finite signed prime-error readouts for the coprime-six Möbius band."""
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path

from engine import ToolError, arithmetic_sieve


MAX_FRESH_CUTOFF = 100_000
FIXTURE_CUTOFFS = (2, 35, 73, 100, 1000, 10_000, 100_000, 1_000_000,
                   10_000_000, 68_226_537, 73_791_943, 77_774_198, 100_000_000)
FIXTURE_SOURCE = (
    "https://github.com/hypatiaa/arithmetic-fourier-rh/blob/"
    "5bfbd9004e93aa4534526ac872b59533fd3716de/proof-atlas/evidence/principal-window/"
)
FIXTURE_RESULTS_SHA256 = "8a56044995f3c5e57ae514dc097873af557797772d3e85283e4f4f62b083ef47"
PROPERTIES = {
    "x": {"type": "integer", "minimum": 2, "maximum": FIXTURE_CUTOFFS[-1],
          "default": 73_791_943, "description": "Integer cutoff X for the band X/2 < n <= X."},
    "mode": {"type": "string", "enum": ["auto", "fixture", "fresh"], "default": "auto",
             "description": "Auto computes through 100000 and uses pinned fixtures at larger landmarks."},
}

_SCALE = 1 << 50
_LOG_TERMS = 16


def _add(left, right):
    return left[0] + right[0], left[1] + right[1]


def _neg(interval):
    return -interval[1], -interval[0]


def _subtract(left, right):
    return _add(left, _neg(right))


def _scaled(interval, factor):
    return tuple(Fraction(value) * factor for value in interval)


def _units(interval):
    return _scaled(interval, Fraction(1, _SCALE))


def _count6(n):
    blocks, rest = divmod(n, 6)
    return 2 * blocks + (rest >= 1) + (rest >= 5)


def _ratio_log_units(n, q):
    """Enclose log(n/q) in units of 2^-50 for 1 <= n/q <= 2."""
    a, b = n - q, n + q
    if not a:
        return 0, 0
    numerator, denominator = a, b
    floor_sum = 0
    for j in range(_LOG_TERMS):
        floor_sum += (2 * _SCALE * numerator) // ((2 * j + 1) * denominator)
        numerator *= a * a
        denominator *= b * b
    # z=(n-q)/(n+q) <= 1/3. The remaining geometric tail is below
    # 2*(1/3)^33/(33*(1-1/9)), which is less than one fixed-point unit.
    return floor_sum, floor_sum + _LOG_TERMS + 1


def _ln_units(n, ln2):
    exponent = n.bit_length() - 1
    lo, hi = _ratio_log_units(n, 1 << exponent)
    return lo + exponent * ln2[0], hi + exponent * ln2[1]


def _signed(interval, sign):
    return interval if sign > 0 else _neg(interval)


def _fresh(x, split):
    is_prime, mu, _, _ = arithmetic_sieve(x)
    ln2 = _ratio_log_units(2, 1)
    psi = [(0, 0)] * (x + 1)
    for prime in range(5, x + 1, 2):
        if is_prime[prime]:
            ln_prime = _ln_units(prime, ln2)
            power = prime
            while power <= x:
                psi[power] = ln_prime
                power *= prime
    for k in range(1, x + 1):
        psi[k] = _add(psi[k - 1], psi[k])

    band_v = 0
    band_log = (0, 0)
    partitions = []
    for first, last in ((1, split), (split + 1, x)):
        prime_sum = (0, 0)
        comb_count = 0
        harmonic = (0, 0)
        for d in range(first | 1, last + 1, 2):
            sign = mu[d]
            if not sign or d % 3 == 0:
                continue
            upper, lower = x // d, x // (2 * d)
            prime_sum = _add(prime_sum, _signed(_subtract(psi[upper], psi[lower]), sign))
            comb_count += sign * (_count6(upper) - _count6(lower))

            # Every nonzero harmonic summand retains its own denominator d.
            floor_reciprocal, remainder = divmod(_SCALE, d)
            reciprocal = floor_reciprocal, floor_reciprocal + bool(remainder)
            harmonic = _add(harmonic, _signed(reciprocal, sign))
            if d > x // 2:
                band_v += sign
                band_log = _add(band_log, _signed(_ln_units(d, ln2), sign))

        partitions.append((_units(prime_sum), comb_count, _units(harmonic)))
    short, long = partitions
    total = (_add(short[0], long[0]), short[1] + long[1], _add(short[2], long[2]))
    return band_v, _units(band_log), short, long, total


def _around(center, radius):
    return center - radius, center + radius


def _fixture(x, split):
    path = Path(__file__).with_name("signed_cofactor_landmarks.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    if data["source_sha256"] != FIXTURE_RESULTS_SHA256:
        raise ToolError("INVALID_FIXTURE", "Signed-cofactor fixture source does not match the published receipt")
    row = data["checkpoints"][str(x)]
    total_units = row["short"] + row["long"]
    if total_units != row["total"]:
        raise ToolError("INVALID_FIXTURE", "Signed-cofactor fixture disagrees with its band total")
    scale = data["scale"]
    log_error = Fraction(data["omegaMax"] * (_count6(x) - _count6(x // 2)), scale)
    band_log = _around(Fraction(-row["total"], scale), log_error)

    # The source's reciprocal weights are binary64 integers in units of 2^-50.
    # Enclose its two reported centers using the source's term bound and 1e-4 margin.
    short_center = _around(Fraction.from_float(float(row["smallCenter"])),
                           Fraction(x * _count6(split), 2 * _SCALE) + Fraction(1, 10_000))
    full_center = _around(Fraction.from_float(float(row["fullCenter"])),
                          Fraction(x * _count6(x), 2 * _SCALE) + Fraction(1, 10_000))
    short_harmonic = _scaled(short_center, Fraction(2, x))
    long_harmonic = _scaled(_subtract(full_center, short_center), Fraction(2, x))
    full_harmonic = _scaled(full_center, Fraction(2, x))

    short_count = row["shortCount"]
    short_prime = _around(Fraction(row["short"], scale) + 3 * short_count, log_error)
    long_prime = _around(Fraction(row["long"], scale) - 3 * short_count, log_error)
    total_prime = _around(Fraction(total_units, scale), log_error)
    return (row["V"], band_log, (short_prime, short_count, short_harmonic),
            (long_prime, -short_count, long_harmonic), (total_prime, 0, full_harmonic))


def _enclosure(interval):
    lo, hi = interval
    return {"lower": str(lo), "upper": str(hi), "approx": float((lo + hi) / 2)}


def _partition(prime_sum, comb_count, harmonic, x):
    comb = _subtract(prime_sum, (3 * comb_count, 3 * comb_count))
    ordinary = _subtract(prime_sum, _scaled(harmonic, Fraction(x, 2)))
    return comb, ordinary


def _comparison(residual):
    return {"residual": _enclosure(residual), "contains_zero": residual[0] <= 0 <= residual[1]}


def signed_cofactor(x=73_791_943, mode="auto"):
    """Compare cofactor sums and the Möbius log band at one exact integer cutoff."""
    if type(x) is not int or not 2 <= x <= FIXTURE_CUTOFFS[-1]:
        raise ToolError("OUT_OF_RANGE", "x must be an integer from 2 to 100000000")
    if mode not in ("auto", "fixture", "fresh"):
        raise ToolError("INVALID_ARGUMENT", "mode must be auto, fixture, or fresh")
    if mode == "auto":
        mode = "fresh" if x <= MAX_FRESH_CUTOFF else "fixture"
    if mode == "fresh" and x > MAX_FRESH_CUTOFF:
        raise ToolError("OUT_OF_RANGE", "Fresh signed-cofactor computation supports x through 100000")
    if mode == "fixture" and x not in FIXTURE_CUTOFFS:
        raise ToolError("OUT_OF_RANGE", f"Fixture cutoffs are {', '.join(map(str, FIXTURE_CUTOFFS))}")

    split = isqrt(x)
    if mode == "fixture":
        v, band_log, short, long, total = _fixture(x, split)
        source = {"kind": "published_landmark", "results_url": FIXTURE_SOURCE + "signed-cofactors-results.json",
                  "reference_url": FIXTURE_SOURCE + "SIGNED_COFACTORS.md",
                  "scan_url": FIXTURE_SOURCE + "signed-cofactors.mjs", "results_sha256": FIXTURE_RESULTS_SHA256,
                  "comparison_method": "Published segmented band and independently verified quotient sums.",
                  "rounding": "Published fixed-point log bounds and reciprocal rounding margins."}
    else:
        v, band_log, short, long, total = _fresh(x, split)
        source = {"kind": "fresh_computation", "comparison_method":
                  "Direct log-weighted band and direct signed cofactor sums from prime-power prefixes.", "rounding":
                  "Integer outward rounding of logs and reciprocals in units of 2^-50 with a bounded log tail."}

    ordinary, centered, harmonic, signed_counts = {}, {}, {}, {}
    for name, partition in (("short", short), ("long", long), ("total", total)):
        prime_sum, count, h = partition
        comb, linear = _partition(prime_sum, count, h, x)
        ordinary[name] = _enclosure(linear)
        centered[name] = _enclosure(comb)
        harmonic[name] = _enclosure(h)
        signed_counts[name] = count

    center_total, ordinary_total = _partition(*total, x)
    reciprocal_correction = _scaled(total[2], Fraction(x, 2))
    return {
        "x": x,
        "split_floor_sqrt_x": split,
        "V": v,
        "definition": {
            "band": "x/2 < n <= x with a(n) = mu(n) when gcd(n,6)=1 and zero otherwise",
            "V": "sum of a(n) over the band",
            "log_weighted_band": "W = sum of a(n) * log(n) over the band",
            "harmonic_weights": "H = sum of a(d)/d over the cofactor range",
            "prime_prefix": "psi6(y) = sum of von Mangoldt weights on n <= y with gcd(n,6)=1",
            "coprime_prefix": "C6(y) = count of positive integers n <= y with gcd(n,6)=1",
            "ordinary": "J = sum of a(d)*(E(x/d)-E(x/(2*d))), with E(y) = psi6(y) - y",
            "comb_centered": "J_* uses the same sum with E_*(y) = psi6(y) - 3*C6(y)",
        },
        "ordinary": ordinary,
        "comb_centered": centered,
        "signed_comb_counts": signed_counts,
        "harmonic_weights": harmonic,
        "log_weighted_band": _enclosure(band_log),
        "comparison": {
            "ordinary_J_plus_W_plus_xH_over_2": _comparison(
                _add(_add(ordinary_total, band_log), reciprocal_correction)),
            "comb_centered_J_star_plus_W": _comparison(_add(center_total, band_log)),
        },
        "evidence": source,
        "scope": "Finite unconditional arithmetic at the reported cutoff. Uses no RH or GRH assumption.",
    }
