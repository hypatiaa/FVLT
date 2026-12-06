"""Independent reference centers for the two normalized 46-moment arrays."""

import json

from sage.all import ComplexBallField, QQ, RealBallField, ZZ


def run(end=691009):
    R = RealBallField(192)
    C = ComplexBallField(192)
    scale = 10**25
    height = QQ(12000701331193)/4
    centre_re = QQ(19)/20
    r = QQ(7)/25
    direct = [C(0) for _ in range(46)]
    reflected = [C(0) for _ in range(46)]
    for n in range(1, end):
        log_n = R(n).log()
        phase = C(0, -height*log_n).exp()
        amp = (-centre_re*log_n).exp()
        a = amp*phase
        b = phase/(n*amp)
        step = r*log_n
        for k in range(46):
            direct[k] += a
            reflected[k] += b
            factor = step/(k+1)
            a *= factor
            b *= factor

    def enclosure(value):
        target = value*scale + R(QQ(1)/2)
        lo = ZZ(target.lower().floor())
        hi = ZZ(target.upper().floor())
        assert lo == hi
        return {"center": str(lo), "ball": str(value)}

    def rows(array):
        return [[enclosure(z.real()), enclosure(z.imag())] for z in array]

    return {"interval": [1,end], "scale": str(scale), "direct": rows(direct), "reflected": rows(reflected)}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
