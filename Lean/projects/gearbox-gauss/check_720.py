"""Verify the positive-phase 720 specialization in Z[z]/Phi_1440(z)."""
from sympy import Poly, ZZ, cyclotomic_poly, symbols

z = symbols("z")
def tooth(k):
    return z ** (k % 1440)

gauss = sum(tooth(j*j) for j in range(720))
# In the standard complex embedding these are the positive square roots.
sqrt_two = tooth(180) + tooth(-180)
sqrt_five = 1 + 2*(tooth(288) + tooth(-288))
expected = 6*(1 + tooth(360))*sqrt_two*sqrt_five
modulus = Poly(cyclotomic_poly(1440, z), z, domain=ZZ)
remainder = Poly(gauss - expected, z, domain=ZZ).rem(modulus)
assert remainder.is_zero
print("PASS  G(720) = 6(1+i)sqrt(10)")
