# Fourier transform of Möbius growth on the ranked lattice

[Lean](GrowthPen.lean) · [Nucleus replay](GrowthPen.log) · [Worked checks](growth135.py) · [Weighted classes](PrimeFold.md) · [Clock](OrientedClock.md)

**Finding.** The exact transform preserves W. Same-parent terms reinforce at order n²/log² n even within each of the two nonconstant frequency groups. On actual Möbius weights the other parents cancel that leading contribution. The analytic comparison below resolves every fixed inverse-log order, which still leaves the uniform O(n) target open.

## Checked finite identities

In the arithmetic-function ring let m(a)=μ(a) log a, with log 0 set to zero. Mathlib gives m ∗ 1 = −Λ, where 1 here denotes the constant-one sequence on positive integers. Convolution by μ yields m=−Λ ∗ μ. This differs from convolving μ with the logarithm. Prime powers are included.

Let V be the squarefree integers a prime to six with n<a≤√3 n, n≥1. Keep the ranked clock J of OrientedClock. Use the pen F(a)=exp(π i s J(a)), s=−2k/N. For any finite V above one Lean proves

    G = Σ_{a∈V} μ(a)F(a)
      = −Σ_{a∈V} Σ_{qd=a} Λ(q) μ(d) F(a) / log a.

It proves the replacement for any finite sum of real-weighted Re(G²), hence for each conductor and the DC term. The identification of the strip weights uses the earlier hand derivation. On V only q=p prime survives. For each site the positive shares log p/log a sum to one. This is a fractional partition of the coefficient, with no claim of a disjoint matching. Each ordered pair gets the product of its two partitions, also totaling one. No independence of those shares is assumed.

The formal two-site difference μ(d)(F(d)−F(dp)) applies to a fresh prime. But d≤√3 n/5<n for every actual parent. With the band mask on F the parent reading vanishes. Spending it against each child would introduce terms absent from W.

## Same-parent asymptotics on the actual population (hand proof)

Put r=√3. For admissible squarefree d prime to six let ν_d put mass log p/log(dp) at each child dp in V. The signed measure is −Σ_d μ(d)ν_d. For a symmetric kernel K on [1,r]² evaluated at (a/n,b/n), write P_K for the sum of the self-forms of ν_d and R_K for all ordered d≠e terms including their signs. These are parent indices, distinct from the site diagonal. The finite block expansion and symmetric replacement inequality are in Lean.

Write A for the region 3/2<xy<2, B for xy<3√3/4 or xy>4/√3. By PrimeFold the kernels are

    W           1 + A
    DC          4/3
    odd (1,5)   (A−B)/2
    even (2,4)  (A+B)/2 − 1/3.

Each letter in a kernel stands for an indicator. The grouped residues are modulo six. Each conjugate residue contributes half its group's real total. A single lower conductor is not asserted to have the grouped asymptotic.

Define

    I_K(n) = ∫_n^(rn) ∫_n^(rn) K(t/n,u/n) dt du / (log t log u)
    C = Σ_{squarefree d, (d,6)=1} 1/d²
      = ζ(2)/[ζ(4)(1+2⁻²)(1+3⁻²)] = 10.8/π².

For every fixed H>0, as n grows,

    P_K =  C I_K(n) + O_H(n²/log^H n)
    R_K = −C I_K(n) + O_H(n²/log^H n).

Here are the details. Use the unconditional [prime number theorem error bounds](https://arxiv.org/abs/2204.01980) for θ. For d≤√n and any interval J within (n,rn], partial summation gives

    ν_d(J) = (1/d) ∫_J dt/log t + O_H(n/(d log^H n)).

Indeed apply θ(x)=x+O_H(x/log^H x) at x=t/d≥√n with weight 1/log t. Excluding primes dividing 6d costs at most O(log(6d)/log n), absorbed uniformly. Endpoints cost at most a constant. Each kernel section is a bounded linear combination of a fixed number of intervals. Replace one argument at a time and use symmetry. The error in a self-form is at most the uniform section error times the combined masses, hence O_H(n²/(d² log^H n)). This is the measure version of the finite transfer lemma. For d>√n the elementary bound ν_d(total)≤rn/d suffices. Both tails cost O(n^(3/2)), absorbed for fixed H. Summing proves the first line.

For the second line use the unconditional [Lee–Leong Mertens estimate](https://arxiv.org/abs/2208.06141). To restrict μ to numbers prime to six, convolve with the indicator of 2^i 3^j. Up to √n the reciprocal weights sum to at most three and the logarithms are comparable. Beyond √n there are O(log² n) terms up to rn each costing O(√n). Thus every interval in the band has signed sum O_H(n/log^H n). Fix one endpoint and apply this to the sections of K, then sum trivially over O(n) endpoints. Consequently P_K+R_K=O_H(n²/log^H n), giving the second line. This last estimate uses a classical weak bound independent of the target. Transforming alone did not generate it. No original O(n) bound, principal-window assumption, RH or GRH enters.

## Size and sign

Uniformly on the fixed scaled square, I_K(n) has leading coefficient ∫∫K times n²/log² n. Let D be the square area, L the area of A, U the area of B. Integration below xy=t for t≤r gives 1−t+t log t, and above xy=t for t≥r gives 3−t−t log(3/t). Hence

    D = (r−1)²
    L = D − 1/2 + log(3/2)/2
    U = 4 − b − c + (b−c) log b,    b=3r/4, c=4/r.

The script encloses r by rational squaring and log x by the atanh series at (x−1)/(x+1) with a geometric tail. The resulting intervals are D in [0.53589,0.53591], L in [0.23862,0.23864], U in [0.12721,0.12724]. Lean checks the following implications of these enclosures.

    odd    (L−U)/2      > 0.055
    even   (L+U)/2−D/3  > 0.004
    W       D+L         > 0.77

Multiply by C for the same-parent coefficients. In particular P_W is asymptotic to approximately 0.84754 n²/log² n. No separate absolute bound O(n) on the self-forms is possible.

## Worked checks and remaining obligation

    n       root W       P_W            R_W              W
    900      12002       12993.456     −12739.456       254
    2000     48059       52406.488     −52154.488       252
    100000   55239598    60448920.067  −60432991.067    15929

The root is d=1. W is computed with integer cutoffs and signs. P uses floating logarithms and R is obtained by subtraction. Through n=2000 the script also compares the original and reconstructed complex DFT at every tick and checks the odd and even totals against the two region formulas. These are numerical checks.

The [candidate Weil formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Defs/Code.lean#L41-L49) retains an explicit main term and asks for a quantitative error. Here the prime-weighted growth law yields a common main term for the two parent contributions, but their separate approximation errors need not be linear. The remaining obligation is simultaneous signed control of the two errors down to O(n). Taking H to depend on n is unjustified. The target stays open.
