"""Independently enclose the next panel's 72 trapezoidal grids in Sage 10.9."""

import json

from sage.all import ComplexBallField, QQ, RealBallField, ZZ


def reference():
    C, R = ComplexBallField(240), RealBallField(240)
    radius, sigma, t = QQ(27) / 100, QQ(19) / 20, QQ(12000701331195) / 4
    I, pi, crossing = C(0, 1), R.pi(), R(QQ(1382017) / 2)
    den, value_den = 10**48, 10**21
    centre = C(sigma, t)
    carrier = C(QQ(1) / 2, QQ(12000701331193) / 4)

    nodes = []
    for j in range(-768, 769):
        z = crossing + (1 + I) * R(QQ(j) / 128)
        ell = z.log()
        kernel = (-carrier * ell + pi * I * z**2).exp() / (2 * I * (pi * z).sin())
        if abs(j) == 768:
            kernel /= 2
        nodes.append((ell, kernel))

    def nearest(x, d):
        temp = x * d + R(QQ(1) / 2)
        floor = ZZ(temp.lower().floor())
        assert floor == ZZ(temp.upper().floor())
        return str(floor)

    def pair(z, d):
        return [nearest(z.real(), d), nearest(z.imag(), d)]

    def grid(s):
        return sum(kernel * (-(s - carrier) * ell).exp() for ell, kernel in nodes) * (1 + I) / 128

    rows = []
    for j in range(36):
        anchor = pair(centre + radius * C(0, j * pi / 18).exp(), den)
        s = C(QQ(anchor[0]) / den, QQ(anchor[1]) / den)
        rows.append({
            "sample": j,
            "anchor": anchor,
            "direct_grid": pair(grid(s), value_den),
            "reflected_grid": pair(grid(1 - s.conjugate()), value_den),
        })
    return {"anchor_scale": str(den), "value_scale": str(value_den), "rows": rows}


if __name__ == "__main__":
    print(json.dumps(reference(), indent=2))
