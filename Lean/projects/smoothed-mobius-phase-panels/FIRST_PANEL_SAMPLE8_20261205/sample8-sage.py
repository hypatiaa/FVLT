"""Generate candidate Sage ball rectangles for sample 8 and its exact rational anchor."""

import argparse
import json
from sage.all import ComplexBallField, QQ, RealBallField


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="Also compute the two short sums and grids")
    parser.add_argument("--grids", action="store_true", help="Also compute the grids and their rounded block centers")
    args = parser.parse_args()
    C = ComplexBallField(128)
    R = RealBallField(128)
    denominator = 10**48
    sigma = R(QQ(996885007970071194189963489227714994920101432840) / denominator)
    height = R(QQ(3000175332798515898093313296176029020616639171213691073677964) / denominator)
    anchor = C(sigma, height)
    angle = R.pi() * 4 / 9
    actual = C(QQ(19) / 20, QQ(12000701331193) / 4) + (QQ(27) / 100) * C(angle.cos(), angle.sin())

    def box(value):
        return [str(value.real()), str(value.imag())]

    def principal(value):
        return (1 - (-R(3).log() * value).exp()) * value.zeta()

    out = {
        "actual_point": box(actual),
        "rational_anchor": box(anchor),
        "actual_principal_three": box(principal(actual)),
        "anchor_principal_three": box(principal(anchor)),
    }
    print(json.dumps(out, sort_keys=True), flush=True)
    if not (args.full or args.grids):
        return

    if args.full:
        raw_direct = C(0)
        raw_reflected = C(0)
        for n in range(1, 691009):
            ell = R(n).log()
            phase = C(0, -height * ell).exp()
            amplitude = ((1 - sigma) * ell).exp()
            raw_direct += phase * amplitude / n
            raw_reflected += phase / amplitude
        out["raw_direct_sum"] = box(raw_direct)
        out["raw_reflected_sum"] = box(raw_reflected)

    I = C(0, 1)
    pi = R.pi()
    crossing = R(QQ(1382017) / 2)

    def grid(s):
        total = C(0)
        blocks = [C(0) for _ in range(4)]
        for j in range(-768, 769):
            w = R(j) / 128
            z = crossing + (1 + I) * w
            numerator = (-s * z.log() + pi * I * z**2).exp()
            value = numerator / (2 * I * (pi * z).sin())
            total += value / 2 if abs(j) == 768 else value
            if -256 <= j < 256:
                blocks[(j + 256) // 128] += value
        def round_center(value):
            shifted = value * 10**18 + QQ(1) / 2
            low = shifted.lower().floor()
            high = shifted.upper().floor()
            if low != high:
                raise ValueError(f"center is ambiguous at the current precision: {shifted}")
            return int(low)
        centers = [[round_center(value.real()), round_center(value.imag())] for value in blocks]
        return box((1 + I) * total / 128), centers

    direct_grid, direct_centers = grid(anchor)
    reflected_grid, reflected_centers = grid(1 - anchor.conjugate())

    out.update({
        "anchor_euler_three": box(1 - (-R(3).log() * anchor).exp()),
        "direct_grid": direct_grid,
        "direct_centers_1e18": direct_centers,
        "reflected_grid": reflected_grid,
        "reflected_centers_1e18": reflected_centers,
        "precision_bits": 128,
    })
    print(json.dumps(out, indent=2, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
