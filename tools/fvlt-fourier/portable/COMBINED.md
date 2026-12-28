# CombinedFourierInstrument · FVLT Fourier 0.29.0
Tool 50 is read-only and runs offline with the Python standard library.

Geometry follows combined-oracle.html in clock-pages at c245847bd23a91fbdda57297a298b7adb6e3445a, functions liftedViews, buildPenGeometry and renderSum. Call tools/call with name CombinedFourierInstrument and one argument object per tick.

    {"Q":6,"t1":1,"t2":5,"rho":1,"betaIndex":0,"pens":"odd","s":0.5}
    {"weightMode":"mobius","indices":[5,6,7],"s":0.5}
    {"weightMode":"mertens","N":30,"indices":[5,6,7],"s":0.5}
    {"weightMode":"explicit","weights":[1,-2,1],"s":1.5}
    {"operation":"oracle","Q":8,"N":30,"a":3,"k":5}

Default read uses the first example. s and rho are JSON numbers with up to 12 decimal places and 18 significant digits. Q=1..64, t1=-8..8, t2=-32..32, radius 0.2..5, betaIndex 0..239 in pi/120. s lies in [0,2Q/gcd(Qt1,t2)] with zero gcd replaced by 1. Reflection and doubling evaluate analytically even outside the UI range. pens is a string odd, both, -1, 0 or 1. odd selects all, both the two outer heads. All lists map in order to c=-1,0,1 before filtering. Weight modes are unit, explicit (three integers of magnitude <=10000), mobius (raw mu(k)), mertens (M(floor(N/k))). Indices are three integers 1..100000, with repeats allowed. N<=100000 and k<=N in Mertens and oracle modes.

The settings object records resolved decimal strings for s and rho. Use JSON numbers on input. viewerQuery is a relative query suffix for the compatible local geometric viewer only. No weighted or online replay is promised. All flat views are returned together. u=pi*t1*s, v=-pi*c*t2*s/Q for outer heads and beta for center. Relative phase u-v drives quotient and Hopf longitude. clifford is the S3 point with radii rho/hypot(1,rho), 1/hypot(1,rho). torus is its stereographic projection. paired uses the two mirror cosines, repeating the carrier for center. Each branch contributes weight*rho*exp(i(u-v)). Complex pairs are [real,imaginary]. Energy is squared magnitude of the complete weighted sum, including all unordered interference pairs 2 Re(z_i conjugate(z_j)). Recompute the reflection with gear 2Q-t2 even at integer ticks. A nonzero carrier offset with asymmetric weights can break the viewer shortcut.

Defect is E(t2,s) E(2Q-t2,s) minus E(t2,2s), with the same beta and weights. No normalization by rho. Geometry is floating point. exact24 uses rational arithmetic when 12*t2*s/Q and 24*s are integers and any active center has betaIndex divisible by 10. Power coefficients ascend from 0 to 7 at z=exp(pi i/12) reduced by z^8-z^4+1. The rational and sqrt3 fields, when present, denote a+b sqrt(3). A null certificate is undecided. For zero beta or no center the patterns field independently checks Laurent coefficients with x=exp(pi i*t2*s/Q) treated as free. Reflected x becomes 1/x on integers and -1/x on strict half ticks. Empty defect polynomial proves an identity for that class. A nonempty polynomial can vanish on specific clocks. All-zero and single-head inputs may be degenerate. No numeric tolerance establishes an identity.

At Q6 gears 5 and 7 the unit products at s=0.5,1.5,2,4 are 4-2 sqrt(3), 1, 16, 0. The strict half identity survives for (1,-2,1). The mu and Mertens examples give defects -4 sqrt(3) and +8 sqrt(3).

The separate real oracle supports Q=8 or 21 with a unit a between 1 and Q-1. It uses -M(floor(N/k))*((ka) mod Q)/Q and groups all k by gcd(k,Q), returning exact numerators over Q. No row residue or sector factor is implicit in an experimental lift.

Audit a clean unpack with Python UTF-8 mode and -B. Run check_install.py, test_combined.py, test_orbit.py, test_typed.py and test_candidate.py. No external engine or Lean build needed.

## Zeta and Ramanujan operations

Use the same CombinedFourierInstrument name. Two more operations run offline.

    {"operation":"phasor","Q":12,"N":120,"sigma":0.5,"height":14.134725}
    {"operation":"coherent","B":6,"X":30}

Phasor takes Q from 1 through 64, N from 1 through 10000, sigma from 0.05 through 0.95 and height from 0 through 199. These are the defaults in the first example. Use up to 12 decimal places. A complex number is [real, imaginary]. Coefficients are exact integers in order 1 through Q. Shell, eta and rawPrefix are finite sums. The folded sum recomputes the shell by divisor floors. Mod12 always compares the two pairs at modulus 12. The corrected field contains numerical Euler-Maclaurin and twin readouts. Its Q=1 shell is null because the plain series diverges here. None of these estimates certifies a zero.

Coherent uses X from 1 through 1000 (default 100), B from 1 through 100000 (default 6). S and energy are reduced rational strings. Append viewerQuery to the matching local combined-oracle.html for either operation.
