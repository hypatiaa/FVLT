# Where the prime-family contribution goes

[Lean](PrimeReturn.lean) · [Nucleus replay](PrimeReturn.log) · [Cross term](return153.py) · [Independent mass check](mass153.py) · [Prime families](PrimePack.md)

## Main conclusion

For V the squarefree sites coprime to six in (n,√3 n], let L be the full population from PrimePack and R its complement in V. Use actual μ and K(a,b)=1+1{3n² < 2ab ≤ 4n²}. Write [S,T] for the signed sum over S × T, D=[L,L], X=[L,R]. With m selected primes, 48m² ≤ D ≤ 54m² and m is asymptotic to (√3/1957−1/1130)n/log n.

For every fixed A>0 the matrix of ordered contributions has the following form, with entrywise errors.

    [L,L]   [L,R]         1  −1
    [R,L]   [R,R]  = D × −1   1   + O_A(n²/log^A n).

In particular X/D tends to −1 and [R,R]/D tends to 1. The two ordered cross terms together offset both positive self-forms at leading order. Each ordered product belongs to one rectangle. There is no matching credit, and no change of prime signs.

This is an asymptotic hand deduction from classical results and finite algebra. It uses neither the desired bound, principal window, RH nor GRH. The matrix pattern resolves the main term, leaving the entire signed remainder to control. For fixed A, n²/log^A n eventually exceeds any fixed multiple of n.

## Prefix argument

For each a the full row equals the full mass plus a prefix ending at floor(2n²/a) minus a prefix ending at floor(3n²/(2a)), all clipped to V. A bound E for each of these three quantities costs at most 3E per row. Summing over any first-coordinate subset S with coefficients of modulus at most one costs at most 3|S|E. This is the finite mechanism checked for integer weights by PrimeReturn.error and compensate. Complex phases use the same triangle inequality by hand.

[Davenport's uniform estimate, Green and Tao, Example 3 and section 5](https://arxiv.org/pdf/math/0606087#page=2) bounds a Möbius prefix twisted by any linear phase by O_A(n/log^A n) at endpoints comparable to n. Empty prefixes cost zero. Fourier expansion of the period-six coprimality mask costs a fixed factor. This gives the same bound uniformly in the frequency of exp(π i s b), including s=0. Therefore [S,L]+[S,R]=O_A(|S|n/log^A n), even with an arbitrary common linear twist on the second coordinate. At zero frequency take S=L and S=R, then use symmetry. This proves the matrix formula.

For one prime family S of size 252 the bound is O_A(n/log^A n). The untwisted [S,L] lies between 48m and 54m by the per-pair computation, so [S,R]/[S,L] tends to −1 uniformly over the chosen primes. No relative claim follows at a vanishing Fourier coefficient.

## Physical residue classes on both coordinates

Fix B>0. For q=3·2^j with j≥1 and q≤log^B n, select any two sets U,T of unit residues modulo q. Restrict rows to U and columns to T by physical site address. The same matrix formula holds with D replaced by

    D × |U| |T| / φ(q)²

and error O_{A,B}(n²/log^A n) for every fixed A. This includes a single class on either side. The shape is uniform over the sets. It does not assert that relative estimates persist for arbitrary complex linear combinations.

First, a periodic mask has a Fourier expansion with coefficient absolute sum at most q. Spend B extra logarithmic powers in Davenport to control full-population row and column sums. Second, evaluate the L by L entry using [Siegel–Walfisz, Theorem 5.4](https://arxiv.org/pdf/1403.4085#page=12). Removing prime powers and partial summation give, for any fixed F, counts in an individual unit class equal to the unrestricted prime count divided by φ(q) up to O_{F,B}(n/log^F n) on every subinterval of the selected prime range. Its endpoints are comparable to n. All selected primes and all 252 cofactors are units modulo q for sufficiently large n.

For fixed cofactors r,s and one prime p, the other prime runs over the full prime interval plus an interval cut by the product inequalities. The restriction on its product with s selects exactly |T| unit classes by invertibility. Replace this restriction by its density with additive cost O_{F,B}(q n/log^F n) per fixed p and cofactor pair. Reverse summation and repeat for U. There are at most n primes and only a fixed number of cofactor pairs. Choose F>A+B+2. This yields the stated L by L entry. Subtract it from the full rows and columns to recover the other entries as in PrimeReturn.matrix. For nonempty U,T the proposed main term is bounded below by a fixed positive multiple of n²/log^(2+2B) n, so choosing A larger gives a relative conclusion as well. This argument supplies no power-scale modulus range.

## Finite reality check

Run both scripts with Python and NumPy. The cross-term script sieves candidates congruent to 1 or 5 modulo six in bounded chunks. It multiplies each distinct small prime with a negative sign and zeros square multiples. At most one prime above √H remains for H=floor(√3 n). The product magnitude reveals whether to flip the sign once more. The script accumulates signed prefixes only at requested endpoints. Products forming the large cutoffs use Python integers. It computes X by subtracting D from [L,V].

    n            m    |L|    prefixes  V mass     D       [L,V]          X
    2263139      1    252       371       −23     48       −7788      −7836
    1130000000   6   1512      2216      8240   1816     −769484    −771300
    3390000000  21   5292      7751     −5939  22198     5724041    5701843

The last cross term is positive. None of these sizes demonstrates the limiting ratio. The prime interval is narrow, and the asymptotic argument gives no usable numerical onset here. The separate mass script checks the whole-band totals via the Mertens divisor recursion and sums over powers of 2 and 3. At the smallest cutoff an ordinary sieve also checks every requested prefix. The larger interior prefixes have no independent replay here. Neither script computes full W at the large cutoffs.

## Remaining obligation

Lean and leanchecker on Nucleus checked the finite integer identities, prefix implications, matrix error propagation and conditional sign estimate. The analytic inputs, application to the physical population and asymptotics are hand mathematics. The critical next quantity is the signed combination ([L,L]+[L,R])+([R,L]+[R,R]). The two row errors can be large individually. A linear bound needs joint control rather than a choice of A depending on n.
