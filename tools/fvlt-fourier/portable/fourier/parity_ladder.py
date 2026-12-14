"""One-particle polynomial selectors, evaluated on rational X_E coordinates."""
from collections import defaultdict
from fractions import Fraction
from math import prod

from transfer import gaussian_scalar_reader, invalid


def step(vector, weights, tagged):
    out = defaultdict(Fraction)
    for energy, coefficient in vector.items():
        sign = 1 if energy % 2 == 0 else -1
        if tagged:
            out[energy] += sign * coefficient
        rate = Fraction(energy, energy + 1) * coefficient
        if energy > 1:
            out[energy - 1] += weights[energy % len(weights)] * rate
        if not tagged and energy > 2:
            out[energy - 2] += rate
    return {e: x for e, x in out.items() if x}


def powers(energy, weights, tagged):
    rows = [{energy: Fraction(1)}]
    for _ in range(5):
        rows.append(step(rows[-1], weights, tagged))
    return rows


def selector(rows, sign, scale):
    # (T^2-I)^2 (I +/- T), using only powers of this same T.
    out = defaultdict(Fraction)
    for degree, coefficient in enumerate((1, sign, -2, -2 * sign, 1, sign)):
        for e, x in rows[degree].items():
            out[e] += coefficient * x / scale
    return {str(e): str(x) for e, x in sorted(out.items()) if x}


def ladder_readout(cutoff, label, even, odd):
    if type(cutoff) is not int or not 1 <= cutoff <= 128:
        invalid("parity_ladder cutoff is the inclusive top energy, from 1 to 128")
    if type(label) is not int or not 1 <= label <= cutoff:
        invalid("label must lie on the selected ladder")
    scalar = gaussian_scalar_reader()
    a, b = scalar(even), scalar(odd)
    if max(abs(a), abs(b)) > 1:
        invalid("Coupling magnitudes must be at most 1")
    weights = (a, b)
    rows = powers(label, weights, True)
    # Removing the diagonal successively gives this coefficient at X_1.
    pivot = prod((weights[e % 2] * Fraction(e, e+1) for e in range(2, cutoff+1)), start=Fraction(1))
    # S^5 X_e = (e-4)/(e+1) X_(e-5). Norm(X_e)^2=e.
    error_squared = max((weights[e % 2]**2 * Fraction(e-4, 2*(e+1))**2 *
                         Fraction(e-5, e) for e in range(6, cutoff+1)), default=Fraction(0))
    lower = powers(label, weights, False)
    four_cycle = powers(label, (a, b, -a, -b), False)
    signed_tail = a*b if label % 2 else -a*b
    bottom = next((e for e in range(cutoff, 1, -1) if not weights[e % 2]), 1)
    scale = 2*(a*b)**2
    return {
        "mode": "parity_ladder", "cutoff": cutoff, "label": label,
        "basis": "X_E, norm squared E; Hilbert error uses normalized vectors",
        "weights_even_odd": [str(a), str(b)], "cyclic_rank": cutoff-bottom+1,
        "top_to_bottom_pivot": str(pivot),
        "even_selector": selector(rows, 1, scale) if scale else None,
        "odd_selector": selector(rows, -1, scale) if scale else None,
        "target_S4_coefficient": str(Fraction(label-3, label+1)) if label>=5 else "0",
        "selector_defined": bool(scale),
        "finite_error_norm_squared": str(error_squared) if scale else None,
        "all_cutoff_error_bound": str(max(abs(a), abs(b))/2) if scale else None,
        "lowering_only_drop4_by_power": [str(row.get(label-4, 0)) for row in lower[:5]],
        "lowering_only_tail_drop4_by_power": ["0","0","1",str(3*a*b),str((a*b)**2)],
        "four_cycle_lowering_drop4_by_power": [str(row.get(label-4, 0)) for row in four_cycle[:5]],
        "four_cycle_tail_drop4_by_power": ["0","0","1",str(signed_tail),str((a*b)**2)],
        "parity_reach_counterexample": {"even_input": 2, "odd_test": 3, "all_polynomial_pairings": "0"} if cutoff >= 3 else None,
        "scope": "Cyclicity from the top and two approximate parity-weighted S^4 selectors. "
                 "The first-state line is invariant. No tower or paper Reach margin is certified."
    }
