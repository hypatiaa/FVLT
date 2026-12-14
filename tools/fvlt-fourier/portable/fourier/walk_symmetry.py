"""Measure the raw complex steps used by the FVLT Walk Explorer tilt panel."""

import math
from decimal import Decimal

import numpy as np

from engine import _require_int
from transfer import invalid


def _number(value, name, low, high):
    if type(value) not in (float, int, Decimal) or not low <= value <= high:
        invalid(f"{name} must be a finite number in [{low}, {high}]")
    return float(value)


def walk_report(N, steps=200, tilt=0, conductor=None, s=0, t1=1, t2=1, n6=1,
                alpha_amp=0, phi1=0, phi3=0):
    """N is the focused base shell, before phi offsets. Addresses begin at one."""
    base = _require_int(N, "N", 1, 65536)
    phi1 = _require_int(phi1, "phi1", -24, 24)
    phi3 = _require_int(phi3, "phi3", 0, base)
    shell = base - phi3 + phi1
    modulus = abs(shell)
    steps = _require_int(steps, "steps", 1, 1000)
    n6 = _require_int(n6, "n6", -1, 1)
    t1 = _require_int(t1, "t1", -5, 5)
    t2 = _require_int(t2, "t2", -1000000, 1000000)
    s = _number(s, "s", -1000000, 1000000)
    tilt = _number(tilt, "tilt", -1, 1)
    alpha_amp = _number(alpha_amp, "alpha_amp", -2, 2)
    q = modulus if conductor is None else _require_int(conductor, "conductor", 1, max(1, modulus))
    if conductor is not None and (not modulus or modulus % q):
        invalid("conductor must divide the absolute effective shell")
    labels = [shell * t1 - t2, shell * t1 + t2]
    result = {
        "kind": "operator_symmetry", "mode": "walk",
        "standing": "Numerical replay of a finite Walk Explorer measurement",
        "base_shell": base, "effective_shell": shell, "phi1": phi1, "phi3": phi3,
        "s": s, "t1": t1, "t2": t2, "n6": n6, "steps": steps, "sample_origin": 1,
        "conductor": q or None, "baseline_tilt": 0, "tilt": tilt, "alpha_amp": alpha_amp,
        "frequency_labels": labels, "signed_label_gap": 2*t2,
        "residues": [j % modulus for j in labels] if modulus else None,
        "gcd_step_modulus": math.gcd(t2, modulus) if modulus else None,
        "units": "mean square of raw complex envelope increments",
    }
    if not modulus or not n6:
        return {**result, "measurement": "empty walk", "before": None, "after": None,
                "display_endpoint_before": [0, 0], "display_endpoint_after": [0, 0]}

    j = np.arange(1, steps + 1)
    # The second strand in computeWalk has the opposite imaginary sign.
    omega = s * math.pi / shell
    z = np.exp(1j * j * (omega * labels[0] / shell)) + np.exp(-1j * j * (omega * labels[1] / shell))
    if n6 < 0:
        z = -np.conj(z)
    tilted = z * j.astype(float)**tilt
    amp = modulus**alpha_amp

    def displayed_endpoint(seq):
        endpoint = np.sum(seq) * amp
        return [float(endpoint.real), float(endpoint.imag)]

    result.update(display_endpoint_before=displayed_endpoint(z), display_endpoint_after=displayed_endpoint(tilted))
    if steps < 2:
        return {**result, "measurement": "at least two increments needed for viewer bars",
                "before": None, "after": None}
    # Folding onto residues preserves all Fourier evaluations at this conductor,
    # including for incomplete windows. The viewer divides by the input length.
    addresses = j % q
    primitive = np.gcd(np.arange(q), q) == 1

    def measure(seq):
        folded = np.zeros(q, dtype=complex)
        np.add.at(folded, addresses, seq)
        bins = np.fft.fft(folded)[primitive] / steps
        return {"full": float(np.vdot(bins, bins).real),
                "line": float(abs(np.sum(bins))**2 / len(bins))}

    before = measure(z)
    return {**result, "measurement": "complete conductor periods" if steps % q == 0 else "finite-window scores",
            "complete_shell_periods": steps % modulus == 0, "before": before,
            "after": measure(tilted) if tilt else before}
