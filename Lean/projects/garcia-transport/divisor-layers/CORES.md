# García cores across surviving blocks

## Exact filter removal

Write C_d(b,r) for the core at rational height b/r for positive integers b,r. Sum w(a) max(2r/b − 1/a, 0) over 1 ≤ a and ar < b with gcd(a,d)=1. Here w is the Möbius weight times the product of q/(q+1) over prime factors, restricted to integers coprime to 6. At r=1 this is the original Sweep.core.

For prime q coprime to 6d, removing the multiples of q gives

    C_{dq}(b,r) = C_d(b,r) + C_{dq}(b,qr)/(q+1).

Repeated prime factors contribute zero. On the remaining multiples the negative weight and the subtraction cancel, and the change of height contributes 1/q. The strict endpoint matters even when q does not divide b.

Iterate until qr ≥ b, then remove the next prime. For squarefree j coprime to 6 every filtered core is a finite positive linear combination of unfiltered readings at the same and smaller heights. Thus the filter itself imposes no alternation. Sign changes must come from the readings or the outer weights. Positivity on abstract inputs leaves open which inputs the arithmetic realizes.

## Error budget

An absolute input error at most E at every scale costs at most E times the product of (1+1/q) over primes dividing j. Multiplying by the outer attenuation gives E/j exactly as an upper bound. For one slot per (j,p), jp ≤ X, absolute outer weights at most one and input error at most 3/√p, aggregate_error bounds the sum of absolute weighted errors by 24√X. This is conditional stability. No estimate for the signed mass of the reconstructed values follows from accuracy alone.

## Masked experiment

Run python masked_cores.py with NumPy. Reuse the Mass selection and block rule. In each dyadic band (X/2,X] retain squarefree heights with least prime above 19 and largest prime at most √n. Omit subsets containing the shortest descending prefix with product at least √n. Keep products j ≤ floor(√X), cofactor p=n/j, and anchor b the last of t² or t²+t below or equal to p for t=floor(√p). Sum attenuated w(n) within each (j,b) before taking absolute values.

Predict all filtered cores from unfiltered prefix readings before revealing the directly filtered values. This deterministic JEPA-inspired mask shares arithmetic inputs. There is no neural training. Nine bands from 2^16 through 2^24 include 288,610 heights. The final two bands extend the Mass experiment. Maximum absolute disagreement was below 2.1e−17 in floating point. The same-scale baseline omits all lower scales.

At X=16,777,216 the unfiltered 2,400 blocks had all negative weights, 1,287 negative cores and 1,113 positive cores. Signed mass 0.552551 against 2.357790 absolute leaves 23.44%. The 46,526 filtered blocks retained 91.52% (1.221626 against 1.334804). Their lower scales added 0.259762 to 0.961865 despite 942 sign reversals relative to the same-scale baseline. Combined retention was 48.05%. Finite cancellation is concentrated in unfiltered blocks. Independent cancellation remains open.

## Verification

Cores.lean imports Mass. Nucleus compiled the module with Lean 4.35.0 and ran leanchecker. See cores.log for the source hash, Mathlib revision and 17 axiom checks. The numerical sampling, implementation and measured counts are outside Lean.

## Integer enclosures

[Python](proof/cores/enclose.py) and [integer intervals](proof/cores/interval.json) place the retained fraction strictly between 0.23435 and 0.23436 for the 2,400 unfiltered frozen blocks at X = 2^24. All 2,400 weights are negative. This finite check is outside Lean.
