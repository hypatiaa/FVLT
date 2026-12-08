"""Reference values from mpmath (30 digits) for the v0.2 zeta functions of zeta-core.js."""
import json, mpmath as mp
mp.mp.dps = 30
pts = []
for sig in (0.05, 0.3, 0.5, 0.7, 0.95):
    for t in (0.5, 3, 7, 14.134725, 21, 30.687, 49.77, 77.7, 120, 199):
        s = mp.mpc(sig, t)
        z = mp.zeta(s); c = z / mp.zeta(1 - s)
        pts.append({"sigma": sig, "t": t, "zeta": [float(z.real), float(z.imag)], "chi": [float(c.real), float(c.imag)]})
json.dump({"points": pts}, open("reference_zeta.json", "w"), indent=1)
print(len(pts), "points")
