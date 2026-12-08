"""Reference values from mpmath (30 digits) for testing zeta-core.js."""
import json, mpmath as mp
mp.mp.dps = 30
ts = [0, 0.3, 1, 3.7, 7, 14.134725, 17.5, 25, 33.3, 50, 61.2, 77.7, 99, 120, 150, 199]
ref = {"points": [{"t": t,
                   "eta": [float(mp.re(v)), float(mp.im(v))],
                   "Z": float(mp.siegelz(t)),
                   "theta": float(mp.siegeltheta(t))} for t in ts for v in [mp.altzeta(mp.mpc(0.5, t))]],
       "zeros": [float(mp.zetazero(k).imag) for k in range(1, 80) if mp.zetazero(k).imag < 200]}
json.dump(ref, open("reference_mpmath.json", "w"), indent=1)
print(len(ref["zeros"]), "zeros below 200")
