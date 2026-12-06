"""Check two actual Riemann–Siegel blocks using one phase pass per block."""

import json
import sys

from sage.all import ComplexBallField, QQ, RealBallField, factorial


def run(full=False):
    R = RealBallField(160)
    C = ComplexBallField(160)
    sigma = QQ(19)/20
    time = QQ(12000701331193)/4
    radius = QQ(27)/100
    root = C(0, 2*R.pi()/36).exp()
    centres = (C(sigma, time), C(1-sigma, time))
    order = 46
    result = []
    blocks = [(1, 691009)] if full else [(1, 513), (690497, 691009)]
    for lo, hi in blocks:
        moments = [[C(0) for _ in range(order)] for _ in centres]
        logs = [R(n).log() for n in range(lo, hi)]
        for log_n in logs:
            phase = C(0, -time*log_n).exp()
            direct = phase * (-sigma*log_n).exp()
            reflected = phase * (-(1-sigma)*log_n).exp()
            step = radius*log_n
            for k in range(order):
                moments[0][k] += direct
                moments[1][k] += reflected
                direct *= -step/(k+1)
                reflected *= step/(k+1)
        error_bound = QQ(2*(hi-lo)*6**order)/factorial(order)
        maximum = [R(0).upper(), R(0).upper()]
        values = []
        check_indices = (0, 8) if full else range(36)
        for j in range(36):
            w = root**j
            shifts = (w, w.conjugate())
            for index, (c,u) in enumerate(zip(centres,shifts)):
                value = C(0)
                for coefficient in reversed(moments[index]):
                    value = value*u+coefficient
                if j in check_indices:
                    reference = sum((-(c+radius*u*(1 if index==0 else -1))*ell).exp() for ell in logs)
                    err = abs(value-reference)
                    assert err.upper() < error_bound
                    maximum[index] = max(maximum[index], err.upper())
                if full:
                    values.append({"sample": j, "sum": ["direct", "reflected"][index],
                                   "model_re": str(value.real()), "model_im": str(value.imag())})
        record = {"half_open": [lo,hi], "certified_taylor_bound": str(error_bound),
                  "direct_verified_max_error": str(maximum[0]),
                  "reflected_verified_max_error": str(maximum[1]), "checks": 2*len(check_indices)}
        if full:
            record["values"] = values
        result.append(record)
    return {"moments_per_sum": order, "blocks": result}


if __name__ == "__main__":
    print(json.dumps(run(full="--full" in sys.argv), indent=2))
