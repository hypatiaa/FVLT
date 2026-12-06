"""Directed interval check for inserting the Lean-checked slab into the contour."""

import json

from sage.all import RealIntervalField


def run():
    I = RealIntervalField(160)
    H = 3000175332800
    T, Q = I(H-2), I(H-1)
    sigma = I(18)/25
    a, k = 1/I("5.5587"), I("3.82113")
    pi = I.pi()

    def edge(t):
        y = t.log()
        return 1-a/y-k/y**3

    def edge_derivative(t):
        y = t.log()
        return (a/y**2+3*k/y**4)/t

    def log_cutoff(t):
        return (pi*t/2-40)/(edge(t)-I(1)/2)

    def kernel_log(t):
        return 253*(24*(t+4)).log()

    old, new = log_cutoff(T), log_cutoff(Q)
    assert edge(Q) > sigma and edge(Q) < 1
    assert new*I("1e-13") < 1
    # Each positive contribution to this derivative decreases for t >= Q.
    outer_slope = 1/(Q*Q.log()) + 1/(2*(Q+3)) + new*edge_derivative(Q)-pi/2
    assert outer_slope < -1 and edge_derivative(Q) < 1
    slab_exponent = (sigma-I(1)/2)*new - pi*T/2
    lower_join_log = kernel_log(T)+slab_exponent
    middle_log = I(2).log()+1+kernel_log(I(3000))-1500*pi
    assert slab_exponent < -10000 and lower_join_log < -10000 and middle_log < -1800

    # Both ends and both signs are included using the existing conservative
    # reciprocal cap 20, even though Lean obtained 100/9 in the joined slab.
    top_join = 160*(Q+3).sqrt()*(-I(40)).exp()
    outer = 4800*Q.log()*(Q+3).sqrt()*(-I(40)).exp()
    slab = 160*(Q-T)*(Q+3).sqrt()*slab_exponent.exp()
    total = top_join+outer+slab+2*lower_join_log.exp()+middle_log.exp()
    assert total < I("0.000002") and total+I("0.960301") < 1

    def bounds(x):
        return [str(x.lower()), str(x.upper())]

    return {
        "old_join_height": H-2,
        "new_join_height": H-1,
        "lean_slab_left_edge": "18/25",
        "old_log_cutoff": bounds(old),
        "new_log_cutoff": bounds(new),
        "gain_in_log_cutoff": bounds(new-old),
        "outer_exponent_derivative_upper": bounds(outer_slope),
        "slab_exponent_upper": bounds(slab_exponent),
        "additional_normalized_contributions": bounds(total),
        "safe_integer_log_cutoff": int(new.lower().floor()),
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
