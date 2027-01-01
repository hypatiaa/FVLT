# Adjacent halves and prime conflicts

[CellPair](CellPair.md) · [BlockPen](BlockPen.md) · [PrimeDilate](PrimeDilate.md) · [PairRows](PairRows.md) · [Lean](CrossHalf.lean) · [Nucleus replay](CrossHalf.log) · [Experiment](halves222.py) · [Data](halves222.csv)

**Hand theorem.** An equivalent running fourth-moment test uses two sites on each side of a common moving cut. Each designated edge crosses the cut. Physical endpoints are all different. For H>X^(1/10) we can forbid every shared prime above H^(1/10) on each edge. The shorter widths use H^(2/5). This changes the test. It gives no new exponent for the Möbius walk. The shared-site row perturbation below does have a power and logarithmic saving relative to its natural running bound.

## Normalization

Use the [BlockPen](BlockPen.md) padded band (X,√3 X], 2≤X≤Y, dy/X over the real line. On the band let f be Möbius restricted to integers coprime to six, zero elsewhere. All norms below use this start measure. For 1≤H≤X^t, t≤2/3, let B be the maximum of one and the supremum of ||S_H||₄/√H through Y for sums on (y,y+H]. In the tests below take H≥2, h=H/2, and denote the sums on (y,y+h] and (y+h,y+H] by A and B' respectively. Write

    C = max(1, sup ||A B'||₂/h).

Then C≤B² and B²≪C. Indeed ||S_H||₄² ≤ ||A²+(B')²||₂ + 2||A B'||₂ and the first term is at most h √(2B⁴+2C²). The weaker bound obtained by using the triangle inequality on A² and (B')² separately would not contract. In particular for B diverging and near records, 2B² ≤ √(2B⁴+2C²)+2C + o(B²), so liminf C/B² ≥ 2−√3. Bounded widths below two cost an absolute constant. A weaker check by expanding the fourth power and using Hölder on the two cubic terms gives 2 ≤ 8r+6r² in the limit with r=C/B².

## The test

Use λ=log X, z=√λ and the same prime weights as [CellPair](CellPair.md). Set a_q=log q/λ for primes q>z and w(x)=f(x) Σ_{q|x,q>z} a_q. Each supported child x=qb reverses its parent's sign in the divided band. At zero physical frequency this gives the incoming amplitude −f(b)a_q. Here we change from the local phase projection to direct neighboring sharp sums. Put

    α = 2/5 for H≤X^(1/10), and 1/10 otherwise,    R=H^α.

For x in the left half and u in the right set M(x,u)=0 if any common prime exceeds R. Otherwise take

    M(x,u) = f(x) f(u) Σ_{q|x,r|u, q,r>z distinct primes} a_q a_r.

Write G=Σ M. Let D(y) sum M(x,u)M(v,w) over ordered edges with x≠v and u≠w. The two halves are disjoint so this leaves four different sites. Prime labels can repeat across edges. No separate allocation of matching capacity across different starts or tuples is claimed. The result at t=2/3 is

    E = max(1, sup ⟨D⟩/h²) ≍ C² ≍ B⁴.

This is a one-sided test even though D can have either sign. By the earlier continuous-to-discrete comparison it targets HitGrid. It imports neither principal-window cancellation, RH, GRH nor an assumed uniform bound on B.

## Exact inversion on common factors

Let J consist of 1 and every squarefree d≤H composed of primes above R and ≥5. A common divisor divides u−x, which is strictly below H. Thus no diagonal correction is needed in the following expansion. Use subscripts d for sums on multiples of d and L,Rt for the two halves. Write S for f sums and T for w sums. Then

    G = Σ_{d∈J} μ(d) [ T_{d,L} T_{d,Rt}
               − Σ_{z<q≤R, q prime ≥5, dq≤H} a_q² S_{dq,L} S_{dq,Rt} ].

This follows by expanding the product of 1−1 over the large common primes. If any exist they exclude all label choices, so it suffices to subtract equal labels at small primes. Signs in this formula are retained in the arithmetic test. We estimate its discrepancy from A B' at near records.

Uniformly Σ_J 1/d ≪ 1 by the Euler product upper bound exp(Σ_{R<p≤H} 1/p). By the elementary partial summation in PrimeDilate the exponent tends to log(1/α). Each d has at most nine prime factors. The following details justify using the **same adjacent product** as the scale budget.

* For m=d or dq as in the expansion, the sums on multiples of m on either half equal μ(m) times the divided sums restricted to cofactors coprime to m. Full divisions preserve the start measure and adjacency. For each excluded prime p the p-free sum is the unrestricted sum plus the p-free sum on the p-divided scale, with all other exclusions kept. Iterate through lengths ≥1, charging O(1) in fourth norm per terminal branch. Process factors of d first. Each has at most ten full powers and there are at most nine such primes. Process the possible last q by one geometric chain. This costs a bounded number of terminal branches independent of H. Each full child through divisor e has H/e≤(X/e)^t and X/e≥X^(1/3), with bounded X harmless. At m>h the entire row is O(1).
* Hence each fourth norm is O(B√(h/m)), since h/m≥1/2. Replacing the coprime cofactor by the unrestricted child costs at most B√(h/m) times [∏_{p|m}(1−1/√p)⁻¹−1] plus O(1). All primes in these m exceed min(z,R), so on divergent records this is o(B√(h/m)) uniformly. For m=1 no exclusion occurs.
* As in CellPair, ||T_d−S_d||₄=o(B√(h/d)) at such records. Replacing log x by log y in the full log term costs O((H/d)H/X)=O(√(h/d)) since H≤X^(2/3). Omitted primes have total share O(log(2λ)/√λ). Their rows use d itself, dq with one additional possibly small prime, or at most one site. For this upper bound the geometric factor for the extra prime is bounded.
* By Hölder and B²≪C the errors in each product are o(C h/m). For the unrestricted child, its two signs multiply to +1 and its norm is at most C h/m by definition, with O(1) for H/m<2. Consequently each product costs at most (1+o(1)) C h/m. The little-oh terms sum uniformly since Σ_J 1/d is bounded and Σ_{q≤V} (log q)²/q = (log V)²/2+O(log(2V)) for V≥1 by PrimeDilate. Without divergence all estimates hold with absolute constant factors.

## The two scale budgets

First restrict to t=1/10. In J there are at most two large primes. Their singleton reciprocal sum tends to log(5/2)<0.917. In a double both primes are in (H^(2/5),H^(3/5)] and cannot both exceed √H. Their unordered product reciprocal sum therefore has upper limit at most

    (log(3/2)²−log(6/5)²)/2 < (0.406²−0.182²)/2 < 0.066.

This subtraction uses the full ordered square, including its diagonal, before discarding the remaining diagonal. The numerical log comparisons follow, for example, by integrating the geometric series for 2/(1−u²) to (x−1)/(x+1), through degree 12 with the geometric tail bound. Equal labels cost at most (α t)²/2 for each d in reciprocal units. Thus at near records of C the relative cost of replacing A B' by G has upper limit bounded by

    0.917 + 0.066 + (1+0.917+0.066)(0.4·0.1)²/2 < 0.985.

In particular liminf ||G||₂/(Ch) ≥ 0.015 along divergent near records in this range. This is a lower bound for detection, not cancellation.

For later stages replace t by min(2/3,10t/(9+t)). If C²/E diverges in the new range and the previous comparison holds, C_old/C→0 since E_old≤E. Near maximizers must be outside the old range. Every nontrivial d in J satisfies d>H^(1/10), so H/d≤(X/d)^t by taking logs. The same holds for dq. Hence all products involving d>1 use the old C for the main child and become negligible in aggregate. The remaining equal-label cost for d=1 is at most (1/10 · 2/3)²/2 < 0.003. Thus liminf ||G||₂/(Ch) ≥ 0.997 on these hypothetical records. The uncapped exponents are 10^j/(10^j+9·9^j), reaching the cap by step 28.

This use of C matters. Charging even the singleton conflict sum to B² would cost log(1/α), which at α=2/5 exceeds the guaranteed 2−√3 fraction of B². The proof takes records of C itself and transports the two halves together before paying for the exclusion of nonfresh factors. It does not assume the prime rows are orthogonal.

## Shared endpoints and a smaller error

For a fixed start let r_x, c_u be the row and column sums of M. Exactly

    D = G² − Σ r_x² − Σ c_u² + Σ M(x,u)².

After fixing an edge subtract its entire row and column, adding the doubly subtracted entry back once. This is an identity on correlations. It makes no matching claim across starts.

There is a quantitative estimate for the rows. Let r⁰_x=w(x)T_Rt and c⁰_u=w(u)T_L, and let

    η = H^(−α) + log²(2+λ)/(1+λ)^(5/2).

Then

    ⟨Σ |r_x−r⁰_x|² + Σ |c_u−c⁰_u|²⟩ ≪ B² h² η.

To see this put m(x)=Σ_{d∈J,d|x} 1. For e=d or dq as above the left-window sum of m(x) on multiples of e has L² norm O(h/e). Expand m² through all integers up to √3 X divisible by e. The at most ten primes of e can be absorbed at constant cost. For each extra prime in the union of the two chosen divisors there are three membership choices, so the total is at most (√3 X/e) times a constant times ∏_{R<p≤H}(1+3/p), uniformly bounded apart from X/e. Apply Cauchy using at most 3h/e sites per window and length h per site. The same argument works on the right.

Expand the row by the same divisor identity. After removing r⁰_x the T terms use only d>1. For the repeated-label part sum over q|x and use Σ a_q²≤4. Cauchy over d|x costs m(x). Then Hölder with the marked count and the fourth norm of the opposite row bounds the integrated square by a constant times

    B² h² [Σ_{d∈J,d>1} 1/d² + Σ_{d∈J} 1/d² Σ_{q>z} a_q²/q²].

The first sum is O(1/R) even over all integers above R. For the second, comparison with the integral of log² u/u² gives the displayed logarithmic term since z=√λ. The same proof applies to columns. This proves the relative saving without choosing records. The base rows have integrated square O(B²h²) by bounded site weights and the T bounds. Thus replacing both squared row totals by their base versions costs O(B² h² √η) after integration. The last entry-square term is O(h²) and must still be included in the exact test.

In particular |⟨D⟩−||G||₂²| ≪ B²h². Hence E≪C². If C²/E diverges, take near records of C along these cutoffs. The shared-site correction divided by C²h² tends to zero since B²≪C. The strictly positive lower limits for ||G||₂/(Ch) above now contradict divergence at the first stage and inductively at every later stage. This completes the hand proof.

**Remaining estimate.** The upper bound ⟨D⟩≤K h² with an absolute K is open and equivalent in running maxima to the original fourth-moment obligation. The saving on the row perturbation still carries B². It does not control G². A direct next test is to group the signed rectangle by the two within-half differences v−x and w−u and isolate which families can be bounded after both endpoint subtractions. The common start forces a single overlap weight for the two differences.

## Verification and finite tests

Lean on Nucleus checks the scalar running comparison with the full cross term under the square root, scale algebra, margins, endpoint separation and the finite rectangular summation identity. The scalar record lemma gives the weaker factor four, sufficient here. The sharper 2−√3 follows by hand by squaring when C/B²<1. The limit arguments, prime sums, row estimates and connection to the walk are hand proofs. No principal-window bound, RH, GRH or random-sign assumption is used.

Run python halves222.py > halves222.csv with NumPy. Integer widths and starts give unit cells of constant sums, and the padded site band ends at floor(√3 X). The signed shuffle keeps the sites, labels and geometry but need not satisfy fresh multiplication. The script checks the common-factor inversion on every potential edge and directly enumerates the disjoint term on selected starts with at least two sites on both sides. Counts are integral. Weights, logs and summed tests are floating diagnostics. The whole fourth column uses XH² and all other moment columns Xh². The last two are the base row and column energy and the squared change of the rows. The collision column is the signed difference of the masked square and disjoint term.

All four finite widths lie in the later range. The 1/10 cutoff is below five and therefore imposes coprimality on supported pairs here. The 4/10 runs are comparisons only. At X=5800,H=320 the 1/10 mask gives 104 possible edges with at least two conflicts and masked energy about 0.07224. The collision contribution about 0.07637 leaves −0.00413. The alternate mask has two multi-conflict edges and leaves +0.00598. These finite observations do not establish asymptotic savings.
