# The modulo-three twist on odd denominators

Let χ be the real character modulo 3, with values 0, 1, and −1 at residues 0, 1, and 2. Write F(y) for the prefix sum of μ(n)χ(n), and O(y) for the same sum over odd n. The atlas uses O(y) as its first nonprincipal mode modulo 12.

## Exact reduction

For every real cutoff, F(y) = O(y) + O(y/2). An even squarefree n has the form 2m with m odd. Both μ and χ change sign when the factor 2 is introduced, giving the plus sign. Multiples of four contribute zero.

With w(y) = y/(log y)²¹, the bounds F(y) = O(w(y)) and O(y) = O(w(y)) are equivalent. For y ≥ exp(100), w(y/2) ≤ 3w(y)/4. In the direction from F to the odd prefix, write O(y) = F(y) − O(y/2) and induct on the integer part of y. The geometric contraction absorbs the smaller cutoff with the same exponent 21. An initial bounded range contributes only to the implied constant. The integer-to-real transfer is also checked in Lean.

## First missing estimate

The outstanding Lean input is `AtlasLog.ThreeIntegerEstimate`. There must exist B > 0 and a cutoff K such that for every integer n ≥ K,

    ‖Σ_{1 ≤ j ≤ n} μ(j) χ(j)‖ ≤ B n / (log n)²¹.

Green and Tao give this estimate in Proposition 3.1 with an extra factor √q in the implied bound. Take q = 3 and A = 21, multiply the normalized mean by n, and absorb √3 into B. Complex conjugation fixes this real character. The theorem therefore settles the requested estimate unconditionally on paper. The Lean declaration `odd21_of_three_integer_estimate` consumes exactly this specialized input. [Green and Tao, section 3](https://aif.centre-mersenne.org/item/10.5802/aif.2401.pdf#page=11)

On the L-function route we checked nonvanishing on Re s ≥ 1 and boundedness of the reciprocal on every compact subset there. The compactness proof gives a separate constant for each set. Shifting a Perron contour requires quantitative control as the height grows. A sufficient next analytic input on that route is a zero-free region of width c/log(3+|t|) for this character, with a polylogarithmic reciprocal bound in a narrower region. The quantitative proof for the principal mode concerns the Riemann zeta function. Its conclusion supplies no such estimate for this Dirichlet L-function.

There is an equivalent geometric readout of the signed numerator. Set P(z,y) = Σ μ(n)zⁿ through y. For z³ = 1 the exact difference P(z,y) − P(z²,y) is (z − z²)F(y). For a primitive cubic root that factor has magnitude √3. Thus a bound on the antisymmetric part at this one frequency suffices. The identity alone gives no decay with y.

## Nucleus check

The two Lean modules use the same Lean 4.35.0 and Mathlib revision as the principal-mode replay. With the project libraries on PREFIX21_LEAN_LIBRARIES, run `python3 replay_prefix21.py OddModThree ThreeAnalytic`. The driver builds them in a fresh directory, runs leanchecker on each module, and audits the axioms of every public theorem. The separate replay log records hashes and verdicts. The integer estimate appears solely as an explicit hypothesis.
