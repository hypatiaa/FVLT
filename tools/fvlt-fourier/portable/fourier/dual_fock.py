"""Exact product and additive Fourier lifts along reduction modulo coprime periods."""

from itertools import islice, product
from math import gcd

from engine import ToolError, _require_int, factorize, totient_from_factors
from transfer import gaussian_row_reader


def _energy(period, modes):
    return period * sum(re * re + im * im for re, im in modes.values())


def _counts(period, top_bins):
    # Negation fixes a primitive character only at order one or two.
    return (top_bins + int(period <= 2)) // 2


def dual_fock_crt(n1, n2, modes1, modes2, mode_limit=16):
    """Input rows [bin, real, imaginary] give alpha = DFT(x)/period."""
    _require_int(n1, "n1", 1, 1_000_000)
    _require_int(n2, "n2", 1, 1_000_000)
    _require_int(mode_limit, "mode_limit", 0, 64)
    if gcd(n1, n2) != 1:
        raise ToolError("INVALID_ARGUMENT", "n1 and n2 must be coprime")
    period = n1 * n2
    read_rows = gaussian_row_reader()
    left = {k: z for (k,), z in read_rows(modes1, 3, n1).items()}
    right = {k: z for (k,), z in read_rows(modes2, 3, n2).items()}
    factors = []
    total_energies = []
    top_energies = []
    for n, modes in ((n1, left), (n2, right)):
        top = {k: z for k, z in modes.items() if gcd(n, k) == 1}
        phi = totient_from_factors(factorize(n))
        total_energy = _energy(n, modes)
        top_energy = _energy(n, top)
        total_energies.append(total_energy)
        top_energies.append(top_energy)
        factors.append(dict(N=n, top_bins=phi, negation_orbits=_counts(n, phi),
                            nonzero_bins=len(modes), nonzero_top_bins=len(top),
                            total_energy=str(total_energy), top_energy=str(top_energy)))

    def sample(i, j, re, im):
        k = (n2 * i + n1 * j) % period
        return dict(i=i, j=j, k=k, conductor=period // gcd(period, k), re=str(re), im=str(im))

    # Each product bin has exactly one source pair. Factor the full energy
    # sums and enumerate only the requested prefix of the Cartesian support.
    product_modes = []
    for i, j in islice(product(sorted(left), sorted(right)), mode_limit):
        a, b = left[i]
        c, d = right[j]
        product_modes.append(sample(i, j, a * c - b * d, a * d + b * c))
    product_count = len(left) * len(right)
    product_result = dict(
        total_energy=str(total_energies[0] * total_energies[1]),
        top_energy=str(top_energies[0] * top_energies[1]),
        nonzero_bins=product_count,
        nonzero_top_bins=factors[0]["nonzero_top_bins"] * factors[1]["nonzero_top_bins"],
        modes=product_modes, modes_truncated=len(product_modes) < product_count,
    )

    # The two axes intersect only at (0,0). Add the Gaussian coefficients
    # there before squaring. This also handles a period-one factor exactly.
    axes = {(i, 0): z for i, z in left.items()}
    for j, (re, im) in right.items():
        a, b = axes.get((0, j), (0, 0))
        axes[0, j] = a + re, b + im
    axes = {ij: z for ij, z in axes.items() if any(z)}
    top_axes = {(i, j): z for (i, j), z in axes.items() if gcd(i, n1) == gcd(j, n2) == 1}
    additive_modes = [sample(i, j, *axes[i, j]) for i, j in islice(sorted(axes), mode_limit)]
    additive = dict(total_energy=str(_energy(period, axes)), top_energy=str(_energy(period, top_axes)),
                    nonzero_bins=len(axes), nonzero_top_bins=len(top_axes),
                    modes=additive_modes, modes_truncated=len(additive_modes) < len(axes))

    phi = factors[0]["top_bins"] * factors[1]["top_bins"]
    return dict(
        kind="dual_fock_crt", N=period, n1=n1, n2=n2, mode_limit=mode_limit,
        standing="Exact finite Gaussian-rational Fourier calculation on coprime periods",
        normalization="alpha = DFT(x)/N, negative-sign forward transform; sum-scale energy = N * sum |alpha|^2",
        index_rule="k = (n2*i + n1*j) mod N",
        counts=dict(top_bins=phi, negation_orbits=_counts(period, phi),
                    factor_negation_orbits_sum=sum(f["negation_orbits"] for f in factors)),
        factors=factors, product=product_result, additive=additive,
    )
