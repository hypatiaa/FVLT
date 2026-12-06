"""Compute rational anchors and auxiliary center proposals for the actual circle."""

import json
import sys

from sage.all import ComplexBallField, QQ, RealBallField, ZZ


def certificates(full=False):
    C = ComplexBallField(240)
    R = RealBallField(240)
    angle = R.pi()/18
    height = QQ(12000701331193)/4
    radius = QQ(27)/100
    centre = C(QQ(19)/20, height)
    den = 10**48
    factor_den = 10**27
    value_den = 10**21
    log3 = R(3).log()
    pi = R.pi()
    I = C(0, 1)
    cross = R(QQ(1382017)/2)
    result = []

    def integer_near(x, scale):
        a = x*scale + R(QQ(1)/2)
        lo = ZZ(a.lower().floor())
        assert lo == ZZ(a.upper().floor())
        return str(lo)

    def pair(z, scale):
        return [integer_near(z.real(), scale), integer_near(z.imag(), scale)]

    if full:
        nodes = []
        for i in range(-768, 769):
            z = cross + (1+I)*R(QQ(i)/128)
            kernel = (pi*I*z**2).exp() / (2*I*(pi*z).sin())
            if abs(i) == 768:
                kernel /= 2
            nodes.append((z.log(), kernel))

        def grid(s):
            # Combine the rapidly varying real exponents before evaluating the product.
            total = sum((-s*logz).exp()*kernel for logz, kernel in nodes)
            return total*(1+I)/128

    for j in range(36):
        sample = centre + radius*C(0, j*angle).exp()
        a, b = pair(sample, den)
        row = {"sample": j, "anchor": [a, b]}
        if full:
            s = C(QQ(a)/den, QQ(b)/den)
            euler = 1-(-s*log3).exp()
            # The argument of the cosine is near the top of its huge exponential range.
            # The complex-ball backend can combine this product with Gamma directly.
            chi = (I*pi*s/2+s*(2*pi).log()-s.log_gamma()).exp()/(1+(I*pi*s).exp())
            row.update({"euler": pair(euler, factor_den), "chi": pair(chi, factor_den),
                        "direct_grid": pair(grid(s), value_den),
                        "reflected_grid": pair(grid(1-s.conjugate()), value_den),
                        "principal": pair(euler*s.zeta(), value_den)})
        result.append(row)
    return {"anchor_scale": str(den), "factor_scale": str(factor_den),
            "value_scale": str(value_den), "rows": result}


if __name__ == "__main__":
    print(json.dumps(certificates(full="--full" in sys.argv), indent=2))
