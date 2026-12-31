# Centering the parent density on a bounded integer clock

[Lean](CenterGrid.lean) · [Nucleus replay](CenterGrid.log) · [Checks](grid136.py) · [Growth law](GrowthPen.md) · [Rank construction](OrientedClock.md)

**Result.** The continuous reference in the parent expansion can be discretized and rounded for O(n) error in the centered product form, independently of the desired bound. The mixed correction remains essential.

## Reference and endpoint accounting (hand deduction)

Take integer n≥10. On (n,√3 n] let g be the atomic squarefree Möbius signal restricted to sites coprime to six. Extend its clock to all integers S prime to six in that band by inserting zeros. Rebuild the ranks on S, which preserves all original product decisions but can change individual frequencies. These zero sites supply no payment or matching capacity.

In the notation of GrowthPen subtract dt/(d log t) from each ν_d for every squarefree d≤n coprime to six, including empty rows. All actual parents are included since the child prime is at least five. After applying the signs −μ(d) the combined reference is v=c dt/log t with

    c = −Σ_{d≤n, (d,6)=1} μ(d)/d.

Summing the divisor identity over m≤n shows that Σ μ(d) floor(n/d) on the same range counts the integers of the form 2^a 3^b up to n. Its absolute value is at most n. Each discarded fractional part costs at most one so |c|≤2. The scalar step is checked in floorBound. This uses no cancellation assumption. The positive allocation of each original child still totals one. Signed reference terms are auxiliary and never claimed as disjoint partners.

Write B for the bilinear form with kernel 1 plus the indicator of 3n²<2xy<4n², and W(u)=B(u,u). This section uses a continuum kernel on real points, with the same values as the original on occupied sites. For any reference v the exact correction is

    W(g) = W(g−v) + 2B(g,v) − W(v).

The candidate [GLn Weil formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Defs/Code.lean#L41-L49) keeps the mass term explicit. Here centering leaves a mixed term as well. No Weil inequality is imported.

## Two rounding steps

Send each real point down to the preceding site of S, clamping the initial gap to the first site. Residues 1 and 5 modulo six have successive gaps 4 and 2. Thus the displacement is at most four. The largest cell has length at most eight. Call the pushed measure a. For n sufficiently large, e.g. log n≥16, each |a_i|≤16/log n≤1. The same conclusion at smaller scales can be checked separately.

If the strip indicator changes on moving either or both arguments, the original product lies within 16n of a boundary by the checked drift inequality. At each fixed first argument the exceptional second coordinates have length at most 32 per boundary, hence at most 64 in total. Since |c|/log n≤1, the mixed error |B(g,v)−B(g,a)| is at most 64n, using at most n original sites. The reference error |W(v)−W(a)| is at most 64n by integrating over an interval shorter than n. The constant kernel contribution is preserved. Therefore |W(g−v)−W(g−a)|≤192n.

Let A_j be the cumulative sum of the a_i in increasing order, A_0=0. Set b_j=floor(A_j)−floor(A_{j−1}). Every contiguous interval has discrepancy strictly less than one by differencing the two fractional parts, including for negative c. Thus b_j is in {−1,0,1}. Each row of the product kernel is the whole interval plus one interval, so its discrepancy is at most two. Both centered signals are bounded by two. The checked stripCost yields

    |W(g−a)−W(g−b)| ≤ 8 card(S) ≤ 8n.

The total cost is at most 200n for log n≥16. The application to measures and intervals is a hand proof. Lean checks the finite algebra, diameter, rounding and conditional bounds. The uncentered reconstruction using b is exact for every n.

## Conductor test

The centered integer signal h=g−b has energy at most 4n. Parseval and the high-frequency multiplier bound of OrientedClock therefore charge at most 6n for Q≤k≤5Q on the new N=6Q clock. The unresolved signed sum is the low part including DC together with 2B(g,b)−W(b). Even a bound on the centered part alone would leave the correction. No principal-window estimate, original bound, RH or GRH is used.

The script uses floating eight-point quadrature per cell and floating DFTs. Integer mask totals are exact for the resulting rounded sequence. This does not certify near-integer floor decisions for the continuous reference.

    n       W(g−a)     W(g−b)    correction     W(g)
    40       16.432        16         23           39
    900     198.800       189         65          254
    2000    211.319       196         56          252
    10000  1361.476      1367        −21         1346
    100000 15924.477    15929          0        15929

At 900 the centered mass is −9, hence DC is 108. The remaining conductors 3·2^j for j=0 through 10 contribute approximately −0.0381, −0.0264, 0.4687, 1.1035, 1.3906, −5.2266, −0.2969, 6.8125, 44.8125, 30.5, 1.5. They total 81 before display rounding. The top two reinforce here. The reported high-frequency bound is by frequency location, not conductor size.
