"""Bounded exact readouts of the positive-label polynomial oscillator model."""
from fractions import Fraction
from math import gcd

from transfer import invalid


PROPERTIES = {
    "mode": {"type": "string", "enum": ["vacuum", "first_modes"], "default": "vacuum"},
    "N": {"type": "integer", "minimum": 1, "maximum": 10**9, "default": 720},
    "cutoff": {"type": "integer", "minimum": 0, "maximum": 10**6, "default": 8,
               "description": "Exclusive upper bound on the smaller mixed-term oscillator label."},
    "m": {"type": "integer", "minimum": 0, "maximum": 512,
          "description": "Vacuum mode index; defaults to 8."},
    "label": {"type": "integer", "minimum": 1, "maximum": 10**6,
              "description": "Input X_k for the ordered first modes; defaults to 7."},
}


def check_bound(name, value):
    spec = PROPERTIES[name]
    if type(value) is not int or not spec["minimum"] <= value <= spec["maximum"]:
        invalid(f"{name} must be an integer from {spec['minimum']} to {spec['maximum']}")
    return value


def vacuum_readout(N, m):
    ordered = []
    total = 0
    for j in range(1, m):
        k = m - j
        if gcd(j, N) == gcd(k, N) == 1:
            total += j * k
            ordered.append([j, k])
    return {"m": m, "readout": "constant coefficient on vacuum 1",
            "retained_ordered_pairs": ordered, "ordered_weight_sum": total,
            "coprime": str(Fraction(total, 2)), "ambient": str(Fraction(m**3 - m, 12)),
            "even_modulus_obstruction": N % 2 == 0}


def first_modes(N, cutoff, k):
    # On degree one at m=1 both pure pair sums are empty. The mixed edge
    # i <-> i+1 exists exactly when 0 < i < cutoff.
    kept = gcd(k, N) == 1

    def route(delta):
        mid = k + delta
        active = 0 < min(k, mid) < cutoff
        kept_mid = active and gcd(mid, N) == 1
        coefficient = k * mid if active else 0
        return {"middle_label": mid if active else None, "outward_coefficient": k if active else 0,
                "outward_readout": k if kept_mid else 0, "return_coefficient": coefficient,
                "compressed_return": coefficient if kept and kept_mid else 0,
                "through_complement": coefficient if kept and not kept_mid else 0}

    # Products act right to left: L1 L-1 raises first.
    up, down = route(1), route(-1)
    bracket = up["return_coefficient"] - down["return_coefficient"]
    projected = bracket if kept else 0
    compressed = up["compressed_return"] - down["compressed_return"]
    return {"input_label": k, "output_bin": k % N, "input_kept": kept,
            "L1_after_Lminus1": up, "Lminus1_after_L1": down,
            "ambient_bracket": bracket, "output_readout": projected,
            "compressed_bracket": compressed,
            "compression_rhs": projected - up["through_complement"] + down["through_complement"]}


def virasoro_readout(mode="vacuum", N=720, cutoff=8, m=None, label=None):
    check_bound("N", N)
    check_bound("cutoff", cutoff)
    if mode == "vacuum" and label is None:
        result = vacuum_readout(N, check_bound("m", 8 if m is None else m))
    elif mode == "first_modes" and m is None:
        result = first_modes(N, cutoff, check_bound("label", 7 if label is None else label))
    else:
        invalid("Use m with vacuum mode or label with first_modes")
    return {"mode": mode, "N": N, "cutoff": cutoff, **result,
            "scope": "Exact finite readout. The all-state infinite commutator remains open."}
