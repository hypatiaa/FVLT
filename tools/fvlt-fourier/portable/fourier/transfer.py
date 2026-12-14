"""Exact blocks of a finite linear map in normalized Fourier coordinates."""
from collections import defaultdict
from fractions import Fraction
from math import gcd, lcm
import re

from engine import ToolError
from isp_example import isp_link
from alpoge_example import alpoge_example


def invalid(message):
    raise ToolError("INVALID_ARGUMENT", message)


def gaussian_scalar_reader():
    """Share one rational-denominator budget across the scalars of a request."""
    denominator = 1

    def scalar(value):
        nonlocal denominator
        if (type(value) not in (str, int) or
                (type(value) is int and abs(value) >= 10**32) or
                not re.fullmatch(r"-?[0-9]{1,32}(/[1-9][0-9]{0,31})?", str(value))):
            invalid("Use an integer or a rational string p/q (up to 32 digits per integer)")
        f = Fraction(value)
        denominator = lcm(denominator, f.denominator)
        if denominator.bit_length() > 1024:
            invalid("The common denominator of this request exceeds 1024 bits")
        return f

    return scalar


def gaussian_row_reader():
    """Share one rational-denominator budget across the rows of a request."""
    scalar = gaussian_scalar_reader()

    def read_rows(rows, width, N):
        if not isinstance(rows, list) or len(rows) > 1024:
            invalid("Expected up to 1024 rows")
        totals = {}
        for row in rows:
            if not isinstance(row, list) or len(row) != width:
                invalid(f"Expected rows of length {width}")
            indices = tuple(row[:-2])
            if any(type(k) is not int or not 0 <= k < N for k in indices):
                invalid("Bin indices must be integers from 0 through N-1")
            a, b = totals.get(indices, (0, 0))
            totals[indices] = a + scalar(row[-2]), b + scalar(row[-1])
        return {key: z for key, z in totals.items() if any(z)}

    return read_rows


def conductor_transfer(N, modes, operator="identity", entries=None, generator=None, subgroup_order=None):
    """Rows are [bin, re, im] or [source bin, target bin, re, im]."""
    if type(N) is not int or not 1 <= N <= 1024:
        invalid("N must be an integer from 1 through 1024")
    read_rows = gaussian_row_reader()
    signal = {k: z for (k,), z in read_rows(modes, 3, N).items()}
    if operator != "sparse" and entries is not None:
        invalid("entries is available for the sparse operator only")
    if operator != "witt" and generator is not None:
        invalid("generator is available for the witt operator only")
    if operator != "subgroup_average" and subgroup_order is not None:
        invalid("subgroup_order is available for subgroup_average only")
    context = None
    if operator == "isp_link":
        matrix, context = isp_link(N)
    elif operator == "subgroup_average":
        if subgroup_order is None:
            invalid("subgroup_average requires subgroup_order")
        projection = alpoge_example(N=N, subgroup_order=subgroup_order, s=0, t=0)
        matrix = {(k, k): (1, 0) for k in projection["surviving_bins"]}
        context = dict(projection["paper"], description="Normalized average of translations by the subgroup, on the cyclic H coordinate. Each surviving Fourier bin has multiplier 1.")
    elif operator == "sparse":
        matrix = read_rows(entries, 4, N)
    elif operator == "identity":
        matrix = {(k, k): (1, 0) for k in range(N)}
    elif operator == "witt":
        # Compress ad(L_j) to one full centered window of integer Witt labels.
        lo = -(N // 2)
        hi = lo + N - 1
        if type(generator) is not int or not lo <= generator <= hi:
            invalid(f"generator must be an integer in [{lo}, {hi}]")
        matrix = {(k % N, (generator+k) % N): (generator-k, 0)
                  for k in range(lo, hi+1) if lo <= generator+k <= hi and k != generator}
    else:
        invalid("Unknown transfer operator")

    sector = [N // gcd(N, k) for k in range(N)]
    conductors = sorted(set(sector))
    input_energy = dict.fromkeys(conductors, 0)
    for k, (a, b) in signal.items():
        input_energy[sector[k]] += N * (a*a + b*b)

    # For a coordinate subspace, invariance is equivalent to every off-sector
    # matrix entry vanishing. A single nonzero entry supplies a basis witness.
    sectors = {d: dict(invariant=True, escape_hs_squared=0, witness=None) for d in conductors}
    for (k, h), (a, b) in sorted(matrix.items()):
        if sector[k] == sector[h]:
            continue
        record = sectors[sector[k]]
        record["invariant"] = False
        record["escape_hs_squared"] += a*a + b*b
        if record["witness"] is None:
            record["witness"] = [k, h, str(a), str(b)]
    for record in sectors.values():
        record["escape_hs_squared"] = str(record["escape_hs_squared"])

    # Keep the complete operator support, including columns silent on this input.
    blocks = defaultdict(list)
    for (k, h), coefficient in sorted(matrix.items()):
        blocks[sector[k], sector[h]].append((k, h, coefficient))
    cells = []
    for (d, e), block in sorted(blocks.items()):
        sums = {}
        terms = []
        for k, h, (a, b) in block:
            if k not in signal:
                continue
            u, v = signal[k]
            re_part, im_part = a*u-b*v, a*v+b*u
            terms.append([k, h, str(re_part), str(im_part)])
            previous_re, previous_im = sums.get(h, (0, 0))
            sums[h] = previous_re + re_part, previous_im + im_part
        energy = N * sum(a*a + b*b for a, b in sums.values())
        cells.append(dict(source=d, target=e, energy=str(energy),
                          status="witnessed" if energy else "silent_for_input",
                          output_modes=[[h, str(a), str(b)] for h, (a, b) in sorted(sums.items())],
                          terms=terms, nonzero_matrix_entries=len(block)))
    return dict(N=N, operator=operator, generator=generator, conductors=conductors,
                paper=context, sector_invariance={str(d): v for d,v in sectors.items()},
                standing="Exact finite Gaussian-rational matrix calculation in normalized Fourier coordinates",
                normalization="alpha=DFT(x)/N; sum-scale energy=N*sum(abs(alpha)^2)",
                missing_cell_status="zero_block", input_energy={str(d): str(v) for d,v in input_energy.items()},
                input_modes=[[k, str(a), str(b)] for k,(a,b) in sorted(signal.items())], cells=cells)
