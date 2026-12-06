"""Propose rational numerical targets for the second Scout panel."""

import json
from pathlib import Path

from sage.all import ComplexBallField, QQ, RealBallField, ZZ


def certificates():
    here = Path(__file__).resolve().parent
    old = json.loads((here / "PANEL_MOMENT_REFERENCE.json").read_text())
    C, R = ComplexBallField(240), RealBallField(240)
    I, pi = C(0, 1), R.pi()
    first_height = QQ(12000701331193) / 4
    centre = C(QQ(19)/20, first_height + QQ(1)/2)
    circle_radius = QQ(27)/100
    cross = R(QQ(1382017)/2)
    anchor_scale, factor_scale, value_scale = 10**48, 10**27, 10**21
    moments = {
        name: [C(*(QQ(row[field]["center"]) / QQ(old["scale"]) for field in (0, 1)))
               for row in old[name]] for name in ("direct", "reflected")
    }

    def integer_near(x, scale):
        a = x*scale + R(QQ(1)/2)
        lo = ZZ(a.lower().floor())
        assert lo == ZZ(a.upper().floor())
        return str(lo)

    def pair(z, scale):
        return [integer_near(z.real(), scale), integer_near(z.imag(), scale)]

    def short(s, direction):
        base_re = QQ(19)/20 if direction == "direct" else QQ(1)/20
        x = (C(base_re, first_height) - s) * (QQ(25)/7)
        value = C(0)
        for coefficient in reversed(moments[direction]):
            value = value*x + coefficient
        return value

    nodes = []
    for i in range(-768, 769):
        z = cross + (1+I)*R(QQ(i)/128)
        kernel = (pi*I*z**2).exp() / (2*I*(pi*z).sin())
        if abs(i) == 768:
            kernel /= 2
        nodes.append((z.log(), kernel))

    def grid(s):
        return sum((-s*logz).exp()*kernel for logz, kernel in nodes)*(1+I)/128

    result = []
    log3 = R(3).log()
    for j in range(36):
        sample = centre + circle_radius*(I*j*pi/18).exp()
        a, b = pair(sample, anchor_scale)
        s = C(QQ(a)/anchor_scale, QQ(b)/anchor_scale)
        reflected = 1-s.conjugate()
        euler = 1-(-s*log3).exp()
        chi = (I*pi*s/2+s*(2*pi).log()-s.log_gamma()).exp()/(1+(I*pi*s).exp())
        result.append(dict(
            sample=j, anchor=[a, b], euler=pair(euler, factor_scale), chi=pair(chi, factor_scale),
            direct_grid=pair(grid(s), value_scale), reflected_grid=pair(grid(reflected), value_scale),
            direct_sum=pair(short(s, "direct"), value_scale),
            reflected_sum=pair(short(reflected, "reflected"), value_scale),
            principal=pair(euler*s.zeta(), value_scale)))
    return dict(anchor_scale=str(anchor_scale), factor_scale=str(factor_scale),
                value_scale=str(value_scale), rows=result)


if __name__ == "__main__":
    print(json.dumps(certificates(), indent=2))
