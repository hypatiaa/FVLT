"""Finite sections of Z + A + rho A*, in the unnormalized X_E basis."""
from collections import defaultdict
from fractions import Fraction as F

from transfer import gaussian_scalar_reader, invalid


def edges(e, top, weights, rho):
    yield e, F((-1)**e)
    if e > 1:
        yield e-1, weights[e % 2] * F(e, e+1)
    if e < top:
        # ||X_e||²=e. The adjoint is taken before the top-edge compression.
        yield e+1, rho * weights[(e+1) % 2] * F(e, e+2)


def apply(state, top, weights, rho):
    out = defaultdict(F)
    for e, x in state.items():
        for j, weight in edges(e, top, weights, rho):
            out[j] += x * weight
    return {e: x for e, x in out.items() if x}


def odd_witness(top, weights, rho):
    # q[e] is a linear functional evaluated on X_e. Its Hilbert
    # representative has squared norm sum |q[e]|²/e.
    q = {1: F(1)}
    for e in range(2, top, 2):
        column = dict(edges(e, top, weights, rho))
        q[e+1] = -column[e-1]*q[e-1]/column[e+1]
    residuals = [sum(weight*q.get(j,0) for j, weight in edges(e,top,weights,rho))
                 + q.get(e,0) for e in range(1,top+1)]
    mass = {e: x*x/e for e, x in q.items()}
    total = sum(mass.values())
    return {
        "q_on_odd_X": [str(q[e]) for e in range(1,top+1,2)],
        "left_eigen_residual_max": str(max(map(abs,residuals))),
        "last_site_mass_fraction": str(mass[top]/total),
        "last_three_mass_fraction": str(sum(x for e,x in mass.items() if e>top-3)/total),
    }


def raised_readout(top, even, odd, raising):
    if type(top) is not int or not 3 <= top <= 128:
        invalid("raised_ladder requires an inclusive cutoff from 3 to 128")
    scalar = gaussian_scalar_reader()
    weights = (scalar(even), scalar(odd))
    rho = scalar(raising)
    if not 0 < rho <= 1 or not all(0 < abs(w) <= 1 for w in weights):
        invalid("Use nonzero coupling magnitudes at most 1 and raising in (0,1]")
    if any(x.denominator > 128 for x in (*weights,rho)):
        invalid("raised_ladder rational denominators must be at most 128")
    first = apply({2:F(1)},top,weights,rho)
    cube = apply(apply(first,top,weights,rho),top,weights,rho)
    bound = 1 + (1+rho)*max(map(abs,weights))
    dark = odd_witness(top,weights,rho) if top%2 else None
    # For three-dimensional contiguous slots with t=J/2, 4t² is
    # a unit-norm square-ideal target in the first slot.
    slots = None
    if top%3 == 0 and top>=9:
        slots = {
            "slot_dimension":3, "slot_count":top//3,
            "target":"u_3 to u_1 in the first slot; zero elsewhere",
            "polynomial_error_floor":str(rho**2/(1+rho**2)),
            "reach_refuted_by_odd_witness": bool(dark and F(dark["last_three_mass_fraction"]) >= F(1,8)),
        }
    return {
        "mode":"raised_ladder","cutoff":top,"weights_even_odd":list(map(str,weights)),"raising":str(rho),
        "TX2_in_X_basis":{str(e):str(x) for e,x in sorted(first.items())},
        "T3_X2_at_X3":str(cube[3]), "operator_norm_upper_bound":str(bound),
        "unit_square_ideal_pairing_squared":str(F(3,2)*(cube[3]/bound**3)**2),
        "parity_reach_margin":"0", "odd_cutoff_witness":dark,
        "parity_split_error_floor":str(rho**4/(1+rho**4)) if top>=6 else None,
        "three_site_slots":slots,
    }
