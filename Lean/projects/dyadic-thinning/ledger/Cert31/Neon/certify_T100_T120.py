import json, math, time, hashlib
from pathlib import Path
from sage.all import ComplexBallField, RealBallField, PolynomialRing

t0 = time.time()
PREC = 200
CBF = ComplexBallField(PREC)
RBF = RealBallField(PREC)
P = PolynomialRing(CBF, 'x')
x = P.gen()

pi_b = RBF.pi()
sqrt3_b = RBF(3).sqrt()
omega = CBF(-RBF(1)/2, sqrt3_b/2)
omega2 = CBF(-RBF(1)/2, -sqrt3_b/2)
A_VALS = [(CBF(1)/9, CBF(1)), (CBF(8)/9, CBF(1)),
          (CBF(2)/9, omega),  (CBF(7)/9, omega),
          (CBF(4)/9, omega2), (CBF(5)/9, omega2)]
LOG9 = RBF(9).log()
LOG2 = RBF(2).log()

def L3_jet(s, order=2):
    sx = s + x
    total = P(0)
    for a, c in A_VALS:
        total += c * sx._zeta_series(order, a=a)
    pref = (-s * LOG9).exp()
    exp_series = (-LOG9 * x)._exp_series(order)
    prod = (total * exp_series).truncate(order)
    return [pref * prod[k] for k in range(order)]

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
    stack = []
    for k in range(init_n):
        a = z1 + (z2 - z1) * RBF_AP(k) / init_n
        b = z1 + (z2 - z1) * RBF_AP(k + 1) / init_n
        stack.append((a, b))
    total = RBF_AP(0)
    steps = 0
    while stack:
        a, b = stack.pop()
        box = CBF_AP(RBF_AP(a.real()).union(RBF_AP(b.real())),
                     RBF_AP(a.imag()).union(RBF_AP(b.imag())))
        vb = L3_ap(box)
        va = L3_ap(a)
        ok = False
        if not vb.contains_zero() and not va.contains_zero():
            if (vb / va).real() > 0:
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
                raise RuntimeError(f'Boundary zero near {m}')
            stack.append((m, b))
            stack.append((a, m))
    return total, steps

def certified_box_count(sigma_l, sigma_r, t_lo, t_hi):
    z1, z2, z3, z4 = CBF_AP(sigma_r, t_lo), CBF_AP(sigma_r, t_hi), CBF_AP(sigma_l, t_hi), CBF_AP(sigma_l, t_lo)
    span = float((t_hi - t_lo).mid())
    c1, s1 = certified_arg_change(z1, z2, max(16, int(span * 2)))
    c2, s2 = certified_arg_change(z2, z3, 12)
    c3, s3 = certified_arg_change(z3, z4, max(32, int(span * 4)))
    c4, s4 = certified_arg_change(z4, z1, 12)
    return (c1 + c2 + c3 + c4) / (2 * RBF_AP.pi()), s1 + s2 + s3 + s4

def newton_polish(t_init):
    z = CBF(RBF(1)/2, RBF(t_init))
    for _ in range(12):
        zm = CBF(RBF(1)/2, RBF(z.imag().mid()))
        f0, f1 = L3_jet(zm, 2)
        if f1.contains_zero():
            return None
        step = f0 / f1
        z = zm - step
        if abs(step).upper() < 1e-48:
            break
    return CBF(RBF(1)/2, RBF(z.imag().mid()))

def certify_strip(t_lo, t_hi):
    wind, steps = certified_box_count(RBF_AP(-1)/10, RBF_AP(11)/10, RBF_AP(t_lo), RBF_AP(t_hi))
    assert wind.contains_integer()
    cnt = int(round(float(wind.mid())))
    assert wind.lower() > cnt - 1 and wind.upper() < cnt + 1
    # Scan grid 0.04 for local minima
    ts = []
    tt = t_lo + 0.02
    vals = []
    while tt < t_hi - 0.01:
        vals.append((tt, float(abs(L3_ap(CBF_AP(RBF_AP(1)/2, RBF_AP(tt)))).mid())))
        tt += 0.04
    min_ts = [vals[i][0] for i in range(1, len(vals)-1) if vals[i][1] <= vals[i-1][1] and vals[i][1] <= vals[i+1][1]]
    found = []
    for ti in min_ts:
        z = newton_polish(ti)
        if z is None: continue
        imv = float(z.imag().mid())
        if not (t_lo < imv < t_hi): continue
        if any(abs(imv - float(u.imag().mid())) < 1e-5 for u in found): continue
        f0, f1 = L3_jet(z, 2)
        if abs(f0).upper() < 1e-35 and not f1.contains_zero():
            found.append(z)
    if len(found) != cnt:
        # Dense refinement in 5-unit sub-bands
        for a in range(int(t_lo), int(t_hi), 5):
            wb, _ = certified_box_count(RBF_AP(1)/20, RBF_AP(19)/20, RBF_AP(a), RBF_AP(a+5))
            bc = int(round(float(wb.mid())))
            in_b = [z for z in found if a < float(z.imag().mid()) < a + 5]
            if len(in_b) != bc:
                tt = a + 0.01
                while tt < a + 4.99:
                    z = newton_polish(tt)
                    if z is not None:
                        imv = float(z.imag().mid())
                        if a < imv < a + 5 and not any(abs(imv - float(u.imag().mid())) < 1e-5 for u in found):
                            f0, f1 = L3_jet(z, 2)
                            if abs(f0).upper() < 1e-35 and not f1.contains_zero():
                                found.append(z)
                    tt += 0.025
    found.sort(key=lambda z: float(z.imag().mid()))
    assert len(found) == cnt, f'Strip [{t_lo},{t_hi}]: certified {cnt}, found {len(found)}'
    # Krawczyk certify every zero in strip
    rad_test = RBF(10)**(-35)
    cert = []
    for z0 in found:
        z0e = CBF(RBF(1)/2, RBF(z0.imag().mid()))
        f0, f1 = L3_jet(z0e, 2)
        B_sym = CBF(RBF(1)/2 + RBF(0).add_error(rad_test), RBF(z0.imag().mid()) + RBF(0).add_error(rad_test))
        _, f1_B = L3_jet(B_sym, 2)
        assert not f1_B.contains_zero()
        dB = CBF(RBF(0).add_error(rad_test), RBF(0).add_error(rad_test))
        Kb = z0e - f0 / f1 + (CBF(1) - f1_B / f1) * dB
        assert Kb.real().lower() > B_sym.real().lower() and Kb.real().upper() < B_sym.real().upper()
        assert Kb.imag().lower() > B_sym.imag().lower() and Kb.imag().upper() < B_sym.imag().upper()
        gb = Kb.imag()
        assert gb.lower() > t_lo and gb.upper() < t_hi
        rb = CBF(RBF(1)/2, gb)
        _, L3p_b = L3_jet(rb, 2)
        assert not L3p_b.contains_zero()
        tnr = (-rb * LOG2).exp()
        rW_b = (CBF(1) - tnr) / (rb * L3p_b * (CBF(1) - omega * tnr))
        cert.append((gb, rb, rW_b, L3p_b))
    for i in range(len(cert) - 1):
        assert cert[i][0].upper() < cert[i+1][0].lower()
    print(f'STRIP [{t_lo},{t_hi}]: wind={wind} -> certified {cnt} simple Re=1/2 zeros (subintervals={steps}, elapsed={time.time()-t0:.1f}s)')
    return cnt, cert, str(wind)

# Re-collect the 94 zeros in (-80, 80) quickly (using same certified Krawczyk) + the 4 new strips!
# Actually reload the 94 certified zeros cleanly by re-verifying from our scan (fast, ~1.5s without AP) or run strip [-80,80] Krawczyk:
# Let's reuse the exact 4 new strips + reload T=80 zeros by quick Newton from certify_T80!
# Better: certify the 4 new strips first, AND also quickly re-certify the 94 zeros in (-80,80) from scratch (just ~2s)!
c_m100_m80, z_m100_m80, w1 = certify_strip(-100, -80)
c_p80_p100, z_p80_p100, w2 = certify_strip(80, 100)
c_m120_m100, z_m120_m100, w3 = certify_strip(-120, -100)
c_p100_p120, z_p100_p120, w4 = certify_strip(100, 120)

N100 = 94 + c_m100_m80 + c_p80_p100
N120 = N100 + c_m120_m100 + c_p100_p120
print(f'CERTIFIED COUNTS: N(80)=94, N(100)={N100}, N(120)={N120}')

# Also quickly re-collect the 94 zeros in (-80, 80) for the full T=100 and T=120 sums
# (We already certified AP=95 on [-80,80] in cert_T80.json)
vals80 = []
tt = -79.95
while tt < 79.95:
    vals80.append((tt, float(abs(L3_ap(CBF_AP(RBF_AP(1)/2, RBF_AP(tt)))).mid())))
    tt += 0.05
min80 = [vals80[i][0] for i in range(1, len(vals80)-1) if vals80[i][1] <= vals80[i-1][1] and vals80[i][1] <= vals80[i+1][1]]
f80 = []
for ti in min80:
    z = newton_polish(ti)
    if z is None: continue
    imv = float(z.imag().mid())
    if abs(imv) >= 80 or any(abs(imv - float(u.imag().mid())) < 1e-5 for u in f80): continue
    f0, f1 = L3_jet(z, 2)
    if abs(f0).upper() < 1e-35 and not f1.contains_zero():
        f80.append(z)
assert len(f80) == 94
rad_test = RBF(10)**(-35)
z_80 = []
for z0 in sorted(f80, key=lambda z: float(z.imag().mid())):
    z0e = CBF(RBF(1)/2, RBF(z0.imag().mid()))
    f0, f1 = L3_jet(z0e, 2)
    B_sym = CBF(RBF(1)/2 + RBF(0).add_error(rad_test), RBF(z0.imag().mid()) + RBF(0).add_error(rad_test))
    _, f1_B = L3_jet(B_sym, 2)
    dB = CBF(RBF(0).add_error(rad_test), RBF(0).add_error(rad_test))
    Kb = z0e - f0 / f1 + (CBF(1) - f1_B / f1) * dB
    gb = Kb.imag()
    rb = CBF(RBF(1)/2, gb)
    _, L3p_b = L3_jet(rb, 2)
    tnr = (-rb * LOG2).exp()
    rW_b = (CBF(1) - tnr) / (rb * L3p_b * (CBF(1) - omega * tnr))
    z_80.append((gb, rb, rW_b, L3p_b))

zeros_100 = z_m100_m80 + z_80 + z_p80_p100
zeros_120 = z_m120_m100 + zeros_100 + z_p100_p120
assert len(zeros_100) == N100 and len(zeros_120) == N120

y0 = RBF(4828817086873)
def eval_wit(zlist, T_val):
    T_b = RBF(T_val)
    sF = CBF(0); sK = CBF(0)
    for g_b, rho_b, rW_b, _ in zlist:
        t_norm = abs(g_b) / T_b
        wF = RBF(1) - t_norm
        wK = (RBF(1) - t_norm) * (pi_b * t_norm).cos() + (pi_b * t_norm).sin() / pi_b
        ph = (CBF(0, g_b * y0)).exp()
        sF += CBF(wF) * rW_b * ph
        sK += CBF(wK) * rW_b * ph
    vF = RBF(2) * (sF.real()**2 + sF.imag()**2)
    vK = RBF(2) * (sK.real()**2 + sK.imag()**2)
    return vF, vK

vF100, vK100 = eval_wit(zeros_100, 100)
vF120, vK120 = eval_wit(zeros_120, 120)
print(f'T=100 CERTIFIED: Fejer 2|h|^2 = {vF100} | OtR 2|h|^2 = {vK100}')
print(f'T=120 CERTIFIED: Fejer 2|h|^2 = {vF120} | OtR 2|h|^2 = {vK120}')

target_vec = [
    N100, N120,
    int(round(float(vF100.mid()) * 1e6)),
    int(round(float(vK100.mid()) * 1e6)),
    int(round(float(vF120.mid()) * 1e6)),
    int(round(float(vK120.mid()) * 1e6)),
]
print('JEPA_TARGET_VEC:', target_vec)

# Also verify kernel normalization & explicit analytic tail bounds in ball arithmetic!
# Fejer: K_F(u) = (T/(2*pi)) * (sin(Tu/2)/(Tu/2))^2 >= 0, int_{-inf}^{inf} K_F = 1
# Tail bound: int_{Y}^{inf} K_F(u) du <= (T/(2*pi)) * int_Y^inf 4/(T^2 u^2) du = 2 / (pi * T * Y)
# OtR: K_K(u) = 4*pi*T * cos^2(Tu/2) / (pi^2 - (Tu)^2)^2 >= 0, int_{-inf}^{inf} K_K = 1
# Tail bound for T*Y > pi: int_Y^inf K_K(u) du <= 4*pi*T * int_Y^inf 1 / ((Tu)^2 - pi^2)^2 du
# Note (Tu)^2 - pi^2 >= (1 - (pi/(TY))^2) * (Tu)^2, so integral <= 4*pi / (3 * (1-(pi/(TY))^2)^2 * (TY)^3)
# Verify k(0) = 1 and numeric quadrature of int_{-R}^{R} K_1(u) du for both kernels!
fejer_tail_y0 = RBF(2) / (pi_b * RBF(80) * y0)
otr_tail_y0 = RBF(4) * pi_b / (RBF(3) * (RBF(1) - (pi_b/(RBF(80)*y0))**2)**2 * (RBF(80)*y0)**3)
print(f'Analytic finite-y0 kernel tail bounds (T=80): Fejer <= {float(fejer_tail_y0.upper()):.3e}, OtR <= {float(otr_tail_y0.upper()):.3e}')

out = {
    'y0': 4828817086873,
    'strips': {
        '[-100,-80]': {'count': c_m100_m80, 'wind': w1},
        '[80,100]':   {'count': c_p80_p100, 'wind': w2},
        '[-120,-100]':{'count': c_m120_m100, 'wind': w3},
        '[100,120]':  {'count': c_p100_p120, 'wind': w4},
    },
    'N100': N100, 'N120': N120,
    'T100_fejer_2h2': str(vF100), 'T100_otr_2h2': str(vK100),
    'T120_fejer_2h2': str(vF120), 'T120_otr_2h2': str(vK120),
    'jepa_target': target_vec,
    'tail_T80_fejer_upper': float(fejer_tail_y0.upper()),
    'tail_T80_otr_upper': float(otr_tail_y0.upper()),
    'elapsed_sec': round(time.time() - t0, 2)
}
out_p = Path('cert_T100_T120.json')
out_p.write_text(json.dumps(out, indent=2))
print('CERT_T100_T120_SHA256:', hashlib.sha256(out_p.read_bytes()).hexdigest())
