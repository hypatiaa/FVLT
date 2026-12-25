import json, math, time, hashlib
from pathlib import Path
from sage.all import ComplexBallField, RealBallField, PolynomialRing

t0 = time.time()
PREC = 200  # ~60 decimal digits, plenty for y0 ~ 4.83e12
CBF = ComplexBallField(PREC)
RBF = RealBallField(PREC)
P = PolynomialRing(CBF, 'x')
x = P.gen()

# Exact primitive cube root omega = exp(2*pi*i/3) = -1/2 + i*sqrt(3)/2
pi_b = RBF.pi()
sqrt3_b = RBF(3).sqrt()
omega = CBF(-RBF(1)/2, sqrt3_b/2)
omega2 = CBF(-RBF(1)/2, -sqrt3_b/2)

# Verify omega^2 + omega + 1 contains 0 and |omega| = 1
assert (omega**2 + omega + 1).contains_zero()
assert (omega2 - omega**2).contains_zero()

# Precompute a/9 in CBF
A_VALS = [(CBF(1)/9, CBF(1)), (CBF(8)/9, CBF(1)),
          (CBF(2)/9, omega),  (CBF(7)/9, omega),
          (CBF(4)/9, omega2), (CBF(5)/9, omega2)]
LOG9 = RBF(9).log()
LOG2 = RBF(2).log()
TWO_PI = 2 * pi_b

def L3_val(s):
    # Certified Arb ball evaluation of L(s, chi_3) = 9^(-s) * sum chi_3(a) * zeta(s, a/9)
    total = CBF(0)
    for a, c in A_VALS:
        total += c * s.zeta(a)
    return (-s * LOG9).exp() * total

def L3_jet(s, order=3):
    # Certified Arb ball evaluation of L(s+x, chi_3) up to x^(order-1): returns [L(s), L'(s), L''(s)/2, ...]
    sx = s + x
    total = P(0)
    for a, c in A_VALS:
        total += c * sx._zeta_series(order, a=a)
    # 9^(-(s+x)) = 9^(-s) * exp(-log(9)*x)
    pref = (-s * LOG9).exp()
    exp_series = (-LOG9 * x)._exp_series(order)
    prod = (total * exp_series).truncate(order)
    return [pref * prod[k] for k in range(order)]

# ------------------------------------------------------------------
# 1. CERTIFIED ARGUMENT PRINCIPLE ON [-0.1, 1.1] x [-80, 80]
# ------------------------------------------------------------------
# For a segment [z1, z2], cover it by complex ball B = (z1+z2)/2 +/- |z2-z1|/2.
# Evaluate L3(B) and L3(z1). If Re(L3(B)/L3(z1)) > 0 strictly, then 0 not in L3(B)
# and the continuous argument change across [z1, z2] is GUARANTEED to be Arg(L3(z2)/L3(z1)) in (-pi/2, pi/2)!
CBF_AP = ComplexBallField(80)
RBF_AP = RealBallField(80)
w_ap = CBF_AP(-RBF_AP(1)/2, RBF_AP(3).sqrt()/2)
w2_ap = CBF_AP(-RBF_AP(1)/2, -RBF_AP(3).sqrt()/2)
A_AP = [(CBF_AP(1)/9, CBF_AP(1)), (CBF_AP(8)/9, CBF_AP(1)),
        (CBF_AP(2)/9, w_ap),      (CBF_AP(7)/9, w_ap),
        (CBF_AP(4)/9, w2_ap),     (CBF_AP(5)/9, w2_ap)]
LOG9_AP = RBF_AP(9).log()

def L3_ap(s):
    tot = CBF_AP(0)
    for a, c in A_AP:
        tot += c * s.zeta(a)
    return (-s * LOG9_AP).exp() * tot

def certified_arg_change(z1, z2, init_n=8):
    # Returns (ball_arg_change, n_subdivisions)
    stack = []
    for k in range(init_n):
        a = z1 + (z2 - z1) * RBF_AP(k) / init_n
        b = z1 + (z2 - z1) * RBF_AP(k + 1) / init_n
        stack.append((a, b))
    total = RBF_AP(0)
    steps = 0
    while stack:
        a, b = stack.pop()
        # Ball covering segment [a, b]
        re_ball = RBF_AP(a.real()).union(RBF_AP(b.real()))
        im_ball = RBF_AP(a.imag()).union(RBF_AP(b.imag()))
        box = CBF_AP(re_ball, im_ball)
        vb = L3_ap(box)
        va = L3_ap(a)
        ok = False
        if not vb.contains_zero() and not va.contains_zero():
            ratio = vb / va
            if ratio.real() > 0:
                v2 = L3_ap(b)
                if not v2.contains_zero():
                    q = v2 / va
                    if q.real() > 0:
                        total += q.arg()
                        steps += 1
                        ok = True
        if not ok:
            m = (a + b) / 2
            if abs(b - a).upper() < 1e-12:
                raise RuntimeError(f'Boundary zero suspected near {m}')
            stack.append((m, b))
            stack.append((a, m))
    return total, steps

def certified_box_count(sigma_l, sigma_r, t_lo, t_hi):
    z1 = CBF_AP(sigma_r, t_lo)
    z2 = CBF_AP(sigma_r, t_hi)
    z3 = CBF_AP(sigma_l, t_hi)
    z4 = CBF_AP(sigma_l, t_lo)
    c1, s1 = certified_arg_change(z1, z2, max(16, int(float((t_hi - t_lo).mid()) * 2)))
    c2, s2 = certified_arg_change(z2, z3, 12)
    c3, s3 = certified_arg_change(z3, z4, max(32, int(float((t_hi - t_lo).mid()) * 4)))
    c4, s4 = certified_arg_change(z4, z1, 12)
    wind = (c1 + c2 + c3 + c4) / (2 * RBF_AP.pi())
    return wind, s1 + s2 + s3 + s4

T = 80
wind80, ap_steps = certified_box_count(RBF_AP(-1)/10, RBF_AP(11)/10, RBF_AP(-T), RBF_AP(T))
print(f'CERTIFIED_AP_BOX [-0.1,1.1]x[-80,80]: wind = {wind80} (subintervals={ap_steps}, elapsed={time.time()-t0:.2f}s)')
assert wind80.contains_integer() and int(round(float(wind80.mid()))) == 95
# Verify unique integer inside wind80
assert wind80.lower() > 94 and wind80.upper() < 96

# ------------------------------------------------------------------
# 2. CERTIFY TRIVIAL ZERO AT s = 0 IS SIMPLE AND UNIQUE IN B_0
# ------------------------------------------------------------------
# L(0, chi_3) = -(1/9) * sum_{a=1}^8 a * chi_3(a) = 0 (even character: a + (9-a) = 9, sum chi_3 = 0)
# Check Krawczyk on B_0 = [-0.05, 0.05] x [-0.05, 0.05]
jet0 = L3_jet(CBF(0), 2)
assert jet0[0].contains_zero(), f'L3(0) should contain 0: {jet0[0]}'
B0 = CBF(RBF(0).add_error(RBF(10)**(-6)), RBF(0).add_error(RBF(10)**(-6)))
jetB0 = L3_jet(B0, 2)
assert not jetB0[1].contains_zero()
kraw0 = -jet0[0]/jet0[1] + (1 - jetB0[1]/jet0[1]) * B0
assert kraw0.real().lower() > B0.real().lower() and kraw0.real().upper() < B0.real().upper()
assert kraw0.imag().lower() > B0.imag().lower() and kraw0.imag().upper() < B0.imag().upper()
print(f'CERTIFIED_TRIVIAL_ZERO s=0: simple unique in [-1e-6,1e-6]^2, L3p(0)={jet0[1]}')

# ------------------------------------------------------------------
# 3. LOCATE & CERTIFY ALL 94 NONTRIVIAL ZEROS ON Re(s)=1/2 IN (-80, 80)
#    INDEPENDENTLY OF WOLFRAM (pure Sage/Arb Newton + Krawczyk)!
# ------------------------------------------------------------------
# Scan |L3_ap(1/2 + i t)| on grid 0.08 and refine every candidate with Newton
def newton_polish(t_init, prec=PREC):
    z = CBF(RBF(1)/2, RBF(t_init))
    for _ in range(12):
        # Take midpoint for Newton step
        zm = CBF(RBF(1)/2, RBF(z.imag().mid()))
        f0, f1 = L3_jet(zm, 2)
        if f1.contains_zero():
            return None
        step = f0 / f1
        z = zm - step
        if abs(step).upper() < 1e-48:
            break
    return CBF(RBF(1)/2, RBF(z.imag().mid()))

# Scan densely on [-80, 80] in steps of 0.12 (also check every 0.04 where needed)
cands = []
t_cur = -79.95
while t_cur < 79.95:
    z = CBF_AP(RBF_AP(1)/2, RBF_AP(t_cur))
    v = L3_ap(z)
    cands.append((t_cur, float(abs(v).mid())))
    t_cur += 0.05

# Local minima of |L3|
min_ts = []
for i in range(1, len(cands) - 1):
    if cands[i][1] <= cands[i-1][1] and cands[i][1] <= cands[i+1][1]:
        min_ts.append(cands[i][0])

found = []
for t_init in min_ts:
    z = newton_polish(t_init)
    if z is None:
        continue
    im_val = float(z.imag().mid())
    if abs(im_val) >= 80:
        continue
    if any(abs(im_val - float(u.imag().mid())) < 1e-5 for u in found):
        continue
    # Check if L3(z) is tiny
    f0, f1 = L3_jet(z, 2)
    if abs(f0).upper() < 1e-35 and not f1.contains_zero():
        found.append(z)

# If any zero missed, check 10-unit sub-bands with certified_box_count
found.sort(key=lambda z: float(z.imag().mid()))
if len(found) != 94:
    print(f'Initial pass found {len(found)} zeros, checking sub-bands...')
    for a in range(-80, 80, 10):
        # exclude s=0 by using sigma_l = 0.05
        wb, _ = certified_box_count(RBF_AP(1)/20, RBF_AP(19)/20, RBF_AP(a), RBF_AP(a+10))
        cnt = int(round(float(wb.mid())))
        in_band = [z for z in found if a < float(z.imag().mid()) < a + 10]
        if len(in_band) != cnt:
            print(f'  Refining [{a},{a+10}]: certified={cnt}, found={len(in_band)}')
            tt = a + 0.01
            while tt < a + 9.99:
                z = newton_polish(tt)
                if z is not None:
                    imv = float(z.imag().mid())
                    if a < imv < a + 10 and not any(abs(imv - float(u.imag().mid())) < 1e-5 for u in found):
                        f0, f1 = L3_jet(z, 2)
                        if abs(f0).upper() < 1e-35 and not f1.contains_zero():
                            found.append(z)
                tt += 0.03
    found.sort(key=lambda z: float(z.imag().mid()))

print(f'Found {len(found)} candidate nontrivial zeros in (-80, 80) (elapsed={time.time()-t0:.2f}s)')
assert len(found) == 94, f'Expected 94 zeros, got {len(found)}'

# ------------------------------------------------------------------
# 4. KRAWCZYK CERTIFICATION OF ALL 94 ZEROS (SIMPLICITY + EXACT Re = 1/2 + DISJOINTNESS)
# ------------------------------------------------------------------
certified_zeros = []  # list of (gamma_ball, rho_ball, rW_ball, L3p_ball)
rad_test = RBF(10)**(-35)
for idx, z0 in enumerate(found):
    # Symmetric square box B = z0 + [-rad, rad] + i*[-rad, rad]
    z0_exact = CBF(RBF(1)/2, RBF(z0.imag().mid()))
    f0, f1 = L3_jet(z0_exact, 2)
    assert not f1.contains_zero()
    B_sym = CBF(RBF(1)/2 + RBF(0).add_error(rad_test),
                RBF(z0.imag().mid()) + RBF(0).add_error(rad_test))
    _, f1_B = L3_jet(B_sym, 2)
    assert not f1_B.contains_zero(), f'Derivative contains 0 at zero {idx}'
    # Complex Krawczyk map: K(B) = z0 - f(z0)/f'(z0) + (1 - f'(B)/f'(z0)) * (B - z0)
    delta_B = CBF(RBF(0).add_error(rad_test), RBF(0).add_error(rad_test))
    K_box = z0_exact - f0 / f1 + (CBF(1) - f1_B / f1) * delta_B
    # Strictly contained in B_sym!
    assert K_box.real().lower() > B_sym.real().lower() and K_box.real().upper() < B_sym.real().upper()
    assert K_box.imag().lower() > B_sym.imag().lower() and K_box.imag().upper() < B_sym.imag().upper()
    # By Krawczyk theorem: unique simple zero in B_sym!
    # By functional equation symmetry (rho <-> 1 - conj(rho)) and symmetry of B_sym about Re=1/2:
    # Re(rho) = 1/2 EXACTLY, and Im(rho) in K_box.imag()!
    gamma_ball = K_box.imag()
    rho_ball = CBF(RBF(1)/2, gamma_ball)
    # Verify rho_ball is strictly inside (-0.1, 1.1) x (-80, 80)
    assert gamma_ball.lower() > -80 and gamma_ball.upper() < 80
    # Compute certified residue rW(rho) = (1 - 2^(-rho)) / (rho * L'(rho, chi_3) * (1 - omega * 2^(-rho)))
    _, L3p_ball = L3_jet(rho_ball, 2)
    assert not L3p_ball.contains_zero()
    two_neg_rho = (-rho_ball * LOG2).exp()
    denom = rho_ball * L3p_ball * (CBF(1) - omega * two_neg_rho)
    assert not denom.contains_zero()
    rW_ball = (CBF(1) - two_neg_rho) / denom
    certified_zeros.append((gamma_ball, rho_ball, rW_ball, L3p_ball))

# Verify pairwise disjointness of all 94 vertical boxes (and disjoint from B0 around s=0)
for i in range(len(certified_zeros) - 1):
    assert certified_zeros[i][0].upper() < certified_zeros[i+1][0].lower()
for g_b, _, _, _ in certified_zeros:
    assert abs(g_b).lower() > 0.1  # far from B0 = [-0.01, 0.01]^2

max_gamma_rad = max(float(g.rad()) for g, _, _, _ in certified_zeros)
min_L3p = min(float(abs(d).lower()) for _, _, _, d in certified_zeros)
print(f'KRAWCZYK CERTIFIED ALL 94 ZEROS: exact Re=1/2, simple, disjoint! max_gamma_rad={max_gamma_rad:.3e}, min|L3p|={min_L3p:.6f}')

# ------------------------------------------------------------------
# 5. CERTIFIED WITNESS AT y0 = 4828817086873 (T = 80: Fejer & OtR)
# ------------------------------------------------------------------
y0 = RBF(4828817086873)

def eval_witness(zeros_list, T_val, y_val):
    T_b = RBF(T_val)
    sum_F = CBF(0)
    sum_K = CBF(0)
    terms_F = []
    terms_K = []
    l1_F = RBF(0)
    l1_K = RBF(0)
    for g_b, rho_b, rW_b, _ in zeros_list:
        ag = abs(g_b)
        if ag.upper() >= T_val:
            continue
        t_norm = ag / T_b
        wF = RBF(1) - t_norm
        wK = (RBF(1) - t_norm) * (pi_b * t_norm).cos() + (pi_b * t_norm).sin() / pi_b
        # Phase exp(i * gamma * y0) computed with certified reduction mod 2*pi!
        phase = (CBF(0, g_b * y_val)).exp()
        tF = CBF(wF) * rW_b * phase
        tK = CBF(wK) * rW_b * phase
        sum_F += tF
        sum_K += tK
        l1_F += wF * abs(rW_b)
        l1_K += wK * abs(rW_b)
        terms_F.append(tF)
        terms_K.append(tK)
    val_F = RBF(2) * (sum_F.real()**2 + sum_F.imag()**2)
    val_K = RBF(2) * (sum_K.real()**2 + sum_K.imag()**2)
    return sum_F, val_F, sum_K, val_K, l1_F, l1_K, terms_F, terms_K

sF80, vF80, sK80, vK80, l1F80, l1K80, tF80, tK80 = eval_witness(certified_zeros, 80, y0)
print(f'T=80 CERTIFIED FEJER: hF = {sF80}')
print(f'T=80 CERTIFIED FEJER: 2|hF|^2 = {vF80}  (lower > 1? {vF80.lower() > 1})')
print(f'T=80 CERTIFIED OtR  : hK = {sK80}')
print(f'T=80 CERTIFIED OtR  : 2|hK|^2 = {vK80}  (lower > 1? {vK80.lower() > 1})')
print(f'T=80 L1 norms: sqrt(2)*l1_F = {RBF(2).sqrt()*l1F80}, sqrt(2)*l1_K = {RBF(2).sqrt()*l1K80}')

# Also compute 94-zero-only projection to T=100 and T=120 (NO zeros above 80 used!) for our fresh JEPA forecast!
_, vF100_94, _, vK100_94, _, _, _, _ = eval_witness(certified_zeros, 100, y0)
_, vF120_94, _, vK120_94, _, _, _, _ = eval_witness(certified_zeros, 120, y0)
print(f'94-ZERO-ONLY projection T=100: Fejer 2|h|^2 = {vF100_94}, OtR 2|h|^2 = {vK100_94}')
print(f'94-ZERO-ONLY projection T=120: Fejer 2|h|^2 = {vF120_94}, OtR 2|h|^2 = {vK120_94}')

# Export exact rational enclosures (10^9 denominator) of all 94 terms for Lean 4!
SCALE = 10**9
def export_terms(terms):
    out = []
    for t in terms:
        rx = int(round(float(t.real().mid()) * SCALE))
        ry = int(round(float(t.imag().mid()) * SCALE))
        # Certified upper bound on |t - (rx/SCALE + i*ry/SCALE)|
        dx = abs(t.real() - RBF(rx) / SCALE)
        dy = abs(t.imag() - RBF(ry) / SCALE)
        err = (dx**2 + dy**2).sqrt()
        # integer ceiling in units of 1/SCALE
        err_int = int(math.ceil(float(err.upper()) * SCALE)) + 1
        out.append([rx, ry, err_int])
    return out

rat_F80 = export_terms(tF80)
rat_K80 = export_terms(tK80)

# Save full T=80 certificate JSON
cert80 = {
    'y0': 4828817086873,
    'T': 80,
    'precision_bits': PREC,
    'arg_principle_box': [-0.1, 1.1, -80, 80],
    'arg_principle_wind': str(wind80),
    'arg_principle_integer': 95,
    'trivial_zero_s0_certified': True,
    'nontrivial_zeros_certified': 94,
    'max_gamma_ball_radius': max_gamma_rad,
    'min_abs_L3p': min_L3p,
    'fejer80_2h2': str(vF80),
    'fejer80_lower': float(vF80.lower()),
    'fejer80_upper': float(vF80.upper()),
    'otr80_2h2': str(vK80),
    'otr80_lower': float(vK80.lower()),
    'otr80_upper': float(vK80.upper()),
    'scale': SCALE,
    'rat_F80_sum': [sum(r[0] for r in rat_F80), sum(r[1] for r in rat_F80), sum(r[2] for r in rat_F80)],
    'rat_K80_sum': [sum(r[0] for r in rat_K80), sum(r[1] for r in rat_K80), sum(r[2] for r in rat_K80)],
    'rat_F80_terms': rat_F80,
    'rat_K80_terms': rat_K80,
    'elapsed_sec': round(time.time() - t0, 2)
}
out_path = Path('cert_T80.json')
out_path.write_text(json.dumps(cert80, indent=2))
print('CERT_T80_SHA256:', hashlib.sha256(out_path.read_bytes()).hexdigest())
print('RAT_F80_SUM:', cert80['rat_F80_sum'])
print('RAT_K80_SUM:', cert80['rat_K80_sum'])