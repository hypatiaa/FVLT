"""Bounded exact readouts of the positive-label polynomial oscillator model."""
from fractions import Fraction
from math import gcd

from parity_ladder import ladder_readout
from raised_ladder import raised_readout
from directed_ladder import directed_readout
from transfer import invalid
from virasoro_polynomial import MODE_LIMIT, STATE_SCHEMA, polynomial_commutator


PROPERTIES = {
    "mode": {"type": "string", "enum": ["vacuum", "first_modes", "polynomial", "parity_ladder", "raised_ladder", "directed_ladder", "hilbert_example"], "default": "vacuum"},
    "N": {"type": "integer", "minimum": 1, "maximum": 10**9, "default": 720},
    "cutoff": {"type": "integer", "minimum": 0, "maximum": 10**6,
               "description": "Exclusive oscillator bound in vacuum/first_modes; inclusive top energy 1..128 in parity_ladder or 3..128 in raised_ladder, 6..128 in directed_ladder, 0..128 in hilbert_example."},
    "m": {"type": "integer", "minimum": -MODE_LIMIT, "maximum": 512,
          "description": "Vacuum index 0..512 (default 8), or signed polynomial index -32..32 (default 1)."},
    "n": {"type": "integer", "minimum": -MODE_LIMIT, "maximum": MODE_LIMIT,
          "description": "Second polynomial mode index, default -1."},
    "state": STATE_SCHEMA,
    "shortcut": {"type": ["integer","string"], "description": "Directed two-step coefficient, default 1."},
    "raising": {"type": ["string","integer"], "description": "raised_ladder adjoint coefficient in (0,1], default 1."},
    "even": {"type": ["string","integer"], "description": "Ladder coupling on even input energies; default 1/4."},
    "odd": {"type": ["string","integer"], "description": "Ladder coupling on odd input energies; default 1/8."},
    "label": {"type": "integer", "minimum": 1, "maximum": 10**6,
              "description": "Input X_k for first_modes (default 7) or parity_ladder (default cutoff)."},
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


def virasoro_readout(mode="vacuum", N=720, cutoff=None, m=None, label=None, n=None, state=None, even=None, odd=None, raising=None, shortcut=None):
    check_bound("N", N)
    if mode == "hilbert_example":
        if any(x is not None for x in (m, n, label, state, even, odd, raising, shortcut)):
            invalid("hilbert_example uses cutoff and the fixed geometric state and modes 2,-2")
        k = 7 if cutoff is None else cutoff
        if type(k) is not int or not 0 <= k <= 128:
            invalid("hilbert_example cutoff must be an inclusive energy from 0 to 128")
        # Conditional on E>K, E-K has geometric law with mean 4/3 and variance 4/9.
        tail = Fraction(1, 4**k)
        mean_multiplier = 4*k + Fraction(1, 2) + Fraction(16, 3)
        return {"mode": mode, "cutoff": k, "state": "sqrt(3) sum_{E>=1} 2^(-E) u_E",
                "domain": "D_infinity by exponential decay", "modes": [2, -2],
                "bracket": "4 T_0 + I/2", "basis": "u_E = X_E/sqrt(E)",
                "multipliers_on_prefix": [str(4*e + Fraction(1, 2)) for e in range(1, k+1)],
                "input_tail_norm_squared": str(tail),
                "output_tail_norm_squared": str(tail * (mean_multiplier**2 + Fraction(64, 9))),
                "scope": "Exact tails for this state. The concrete infinite-mode assembly uses the written proof; Lean verifies the abstract transfer under its block hypotheses."}
    if mode == "directed_ladder":
        if any(x is not None for x in (label, even, odd, raising, m, n, state)):
            invalid("directed_ladder compares fixed reciprocal first modes; use cutoff and shortcut")
        return directed_readout(21 if cutoff is None else cutoff, 1 if shortcut is None else shortcut)
    if shortcut is not None:
        invalid("shortcut belongs to directed_ladder")
    if mode == "raised_ladder":
        if any(x is not None for x in (m,n,state,label)):
            invalid("raised_ladder uses cutoff, even, odd, and raising")
        return raised_readout(21 if cutoff is None else cutoff, "1/4" if even is None else even,
                              "1/8" if odd is None else odd, 1 if raising is None else raising)
    if raising is not None:
        invalid("raising belongs to raised_ladder mode")
    if mode == "parity_ladder":
        if m is not None or n is not None or state is not None:
            invalid("parity_ladder uses cutoff, label, even, and odd")
        top = 6 if cutoff is None else cutoff
        return ladder_readout(top, top if label is None else label,
                              "1/4" if even is None else even, "1/8" if odd is None else odd)
    if even is not None or odd is not None:
        invalid("even and odd belong to ladder modes")
    if mode == "polynomial":
        if cutoff is not None or label is not None:
            invalid("Polynomial mode uses state and evaluates the stabilized operators without a cutoff")
        result = polynomial_commutator(N, 1 if m is None else m, -1 if n is None else n,
                                       [{"coefficient": 1, "labels": [7]}] if state is None else state)
        return {"mode": mode, "N": N, **result,
                "scope": "Exact ambient rational polynomial action; conductor readout applied last."}
    if n is not None or state is not None:
        invalid("n and state belong to polynomial mode")
    cutoff = 8 if cutoff is None else cutoff
    check_bound("cutoff", cutoff)
    if mode == "vacuum" and label is None:
        m = check_bound("m", 8 if m is None else m)
        if m < 0:
            invalid("Vacuum index m must be nonnegative")
        result = vacuum_readout(N, m)
    elif mode == "first_modes" and m is None:
        result = first_modes(N, cutoff, check_bound("label", 7 if label is None else label))
    else:
        invalid("Use m with vacuum mode or label with first_modes")
    return {"mode": mode, "N": N, "cutoff": cutoff, **result,
            "scope": "Exact finite readout. The stabilized ambient bracket holds on rational polynomials."}
