# Div(720) geometry · Marked divisors and one-point spaces

31 December 2026 · Lean 4.35.0 · Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679

## Decision

Scout accepted the original 35 repaired theorem proofs and 57 additional theorems. Six fresh modules passed Lean with warnings treated as errors and separate leanchecker invocations. Audit.lean checked the dependencies of all 92 theorems. Only propext, Classical.choice and Quot.sound are permitted. See [replay.log](replay.log), [audit queries](Audit.lean). The public log omits the temporary build directory name.

For the curve E over F₂ given by y²+y=x³, the signed marked ideal criterion now has a fraction-field witness including the coefficient at infinity. For the one-point spaces the positive pole orders are exactly 2,3,4,… and the dimension is n for every n ≥ 1. These results have no supplied Picard congruence, dimension-jump or Riemann–Roch hypothesis.

## 1. Finite places and the projective chart

Read [Projective.lean](Projective.lean), [Bridge.lean](Bridge.lean) and [Infinity.lean](Infinity.lean) in namespace FVLT.Geometry. The model records the invertible fractional ideal on the affine complement of O and a signed integer at O. The entire finite ideal is stored, including any other finite places. Marks 2,3,5 correspond externally to O,P,Q. This assignment is a choice.

For a nonzero affine function f define wt(f) as the polynomial degree of its norm to F₂[X]. For a fraction f/g set

    divOf(f/g) = ( (f)/(g), wt(g) − wt(f) ).

The second component is computed independently of the prescribed triple. Theorems same_degree and same_infinity show why the finite ideal uniquely determines that integer for principal pairs. Theorems represents, unique_div, well_defined, div_mul and fractionOrder give fraction independence and the product law. Theorem ultrametric in [Orders.lean](Orders.lean) checks the valuation inequality for nonzero summands with nonzero sum. The order is normalized by the parameter x/y.

The ideal product and tangent calculations give chart(x) = (IJ,−2) and chart(y) = (I³,−3), with I=(x,y) and J=(x,y+1). Theorems Xdiv and Ydiv prove both computations. At O=[0:1:0], t=X/Y and z=Z/Y satisfy z+z²=t³. Theorems atO and genericPoint check the point and generic chart in Mathlib's projective Weierstrass equation. Theorems uniformizer and zOrder give orders 1 and 3 respectively.

Theorems marked_divisor, projective_iff and projectiveBasis yield

    ∃ u ∈ Kˣ with divOf u = (I^b J^c, a)
      ↔ Principal(a,b,c)
      ↔ a+b+c = 0 and 3 divides b−c
      ↔ (a,b,c) = m(−2,1,1) + n(1,−2,1) for some integers m,n.

The backwards direction uses the actual class-group computation and uniqueness at O. The forwards construction uses powers of x and y. See [ScoutGeometry.lean](ScoutGeometry.lean) for principal_iff and the original marked lattice proofs.

## 2. Pole orders and one-point Riemann–Roch spaces

[Spaces.lean](Spaces.lean) uses the unique decomposition p(x)+q(x)y. Mathlib's norm formula gives maximum degree max(2 deg p, 2 deg q+3) with bottom degree for the zero polynomial. The two nonzero weights have different parity. Membership in L(nO) is equivalent to

    deg p < floor(n/2)+1
    deg q < floor((n−1)/2)

Here subtraction on natural numbers saturates at zero. The coordinate bounds define an actual finite-dimensional linear space. Bridge.lean maps it into the function field as rr n. Theorem regular_iff proves that the finite ideal lies inside the unit ideal exactly for regular affine functions. Theorem sections proves that a nonzero rational function belongs to rr n exactly when it is regular on the affine open and its order at O is at least −n. Zero belongs automatically.

Theorems rrDim and onePointRR compute dim rr 0 = 1 and dim rr n = n for n ≥ 1. Theorems witness, actual_gap and allGaps give every pole order ≥ 2 and exclude 1, without constraining other zeros to the marks. Theorem actual_inc supplies the missing inclusion for gapGenus. Theorem jump verifies growth at every supported positive order. Theorem gap_formula proves directly for n ≥ 1

    dim rr n + number of positive gaps = n + 1.

The original genusBound is an abstract implication. The new applyGenus uses the actual dimensions and jump. Its argument about an externally specified g still requires the large-degree equality. Theorem genus_unique shows exactly when that equality holds here. The actual gap count equals one without that assumption.

## 3. Scope for the atlas

This is a concrete two-part divisor model and a direct computation for nO on this curve. No comparison is claimed with a separate scheme-theoretic Cartier or Weil divisor library, the stalk at O, or sheaf cohomology. No general product formula, arbitrary-divisor Riemann–Roch theorem or identification of cohomological genus was used or derived. The marked clock is a finite observation. No analytic cancellation estimate follows.

## 4. FVLT and replay evidence

Fresh FVLT Fourier DivisorCAT0 calls at N=720 and all 30 divisors returned the box (30,59,38,8). The finite audit in [check_live.py](check_live.py) checks [live.json](live.json). Rank and J=(b−c) mod 3 distinguish 20 classes. Adding valence distinguishes 26. Adding c gives all 30. Rank, J and c alone already recover all vertices since b=(J+c) mod 3 lies in {0,1,2}. The original exact.py and verify.py also passed in the clean build, including 40,401 signed products and pole witnesses through 10,000.

From this directory, with MATHLIB_PROJECT set to an absolute Lake project using the pinned built Mathlib and Lean toolchain, run

    sha256sum -c SHA256SUMS
    python3 check_live.py
    bash replay.sh

The replay creates an isolated scratch directory, regenerates the combined source, checks arithmetic, compiles the modules in sequence and checks all axiom reports. The component files are inputs to assemble.py. Import only the combined module in the downstream chain. Repairs include splitting the small exponent interval, deciding the finite field cases before introducing dependent variables, and using integer group-action lemmas. The original box bound on a remains in its type with an underscore-prefixed binder.
