# What a second arithmetic exchange pays for

[Lean](SecondSwap.lean) · [Integer experiment](swap_check.py) · [Cases](swap.csv)

**Hand result.** The two sectors odd under the new exchange cost at most 6D in total absolute value, including the old singles. Both even sectors remain. No principal-window estimate, RH or GRH enters.

## One partition

Use the D squarefree sites V coprime to six in (n, floor(√3 n)]. Put K(d,e)=1+[3n²<2de≤4n²], A=Kμ and W=⟨μ,A⟩. The diagonal counts D plus the sites with 3n²<2d²≤4n². Every squarefree refactorization preserving de preserves μ(d)μ(e)=(-1)^(Ω(de)), even when the factors overlap. A sign-reversing move must change the product.

Let J exchange |4a−3b|=1 partners and fix singles as in [Boundary34](Boundary34.md). Sort lower partners, upper partners and singles separately. Upper order agrees with lower order by 3b=4a±1. On each list S swaps consecutive sites starting with the first and fixes an odd tail. Thus JS=SJ. This is arithmetic ordering on the filtered population, independent of the signs. Each endpoint belongs to one joint orbit. A quartet is one accounting unit, never two matching allowances.

For signs s,t let Pst=(I+sJ)(I+tS)/4 and Wst=⟨Pst μ,Pst A⟩. These are orthogonal projections summing to I because J and S are commuting self-adjoint involutions. Hence W=Σ Wst. We never commute K past a projector. Singles have only s=+, and the constant part T² with T=Σ μ belongs to ++.

## The uniform gain

On any one list write x,y for consecutive S partners with x<y. The reading A(x) is T plus the difference of signed prefixes at R(x)=floor(2n²/x) and L(x)=floor(3n²/(2x)). Therefore

    |A(x)−A(y)| ≤ #V∩(R(y),R(x)] + #V∩(L(y),L(x)].

Each cut decreases so each family of intervals on that list has disjoint interiors and the half-open convention counts every column at most once per cut. Equivalently the two ranks drop at most D each. These are variation estimates on readings, with no allocation of a column as a matching partner. For any |f|≤1,

    ⟨f,(I−S)A/2⟩ = Σ_pairs ((f(x)−f(y))/2)(A(x)−A(y)).

The three lists cost at most 6D. Take f=μ and f=Jμ. The two results are W(+,-)+W(-,-) and W(+,-)−W(-,-). The maximum of their absolute values equals |W(+,-)|+|W(-,-)|. Thus |W|=O(n) is equivalent to |W(+,+)+W(-,+)|=O(n). Ordinary absolute variation already controls the discarded part.

A sharper next target uses m=(I+S)μ/2. By symmetry of K and the same estimate with Km as the reading and μ as the weight (the prefix bound holds for every input bounded by one), |W−⟨m,Km⟩|≤12D. Only equal-sign pairs and odd tails remain in m. Each tail can be removed at cost at most 4D per site by deleting its row and column. The exact arithmetic problem is now the combined signed form on equal-sign pairs. Iterating with ever larger blocks needs a fresh bound on their signed masses.

## A test of positivity inside the joint even remainder

Here is a hand obstruction to a bounded operator estimate even after finitely many linear constraints. For any fixed r choose 4r disjoint increasing small intervals inside (1.31,1.32) with centers x_i. Choose descending companion intervals centered just above 2/x_i inside (1.50,1.54). By taking the offsets and widths sufficiently small, after scaling by n the row-column kernel is 2 for i<j and 1 otherwise. Indeed the diagonal lies strictly above the upper product cutoff, earlier rows lie below it and all products clear the lower cutoff. The row-row kernel is constant 2 and the column-column kernel constant 1.

All low sites are J-fixed by the core inequalities. High sites cannot be lower partners. High sites congruent to 5 modulo 24 have no odd lower partner. Both kinds of intervals contain linearly many singles. In length L proportional to n, the progression 5 mod 24 contributes L/24+O(1) integers. For j≥5 coprime to six up to √(2n), excluding multiples of j² costs at most L/(24j²)+1 each, with Σ 1/j²≤1/4. Only two singles per interval can lose a consecutive S partner at its ends, including a possible tail. Choose the same even b proportional to n in each required interval as whole S-pairs.

In each consecutive group of four indices take u equal to +1 on b rows of the first interval and −1 on b rows of the third. Take v similarly on columns of the second and fourth. Extend by zero. These contrasts have mean zero and are fixed by both J and S. Their self forms vanish. The mixed form is b²(2−2−1+2)=b². Different groups have zero cross terms by separation. Consequently

    ⟨u±v,K(u±v)⟩ = ±2b²,       ‖u±v‖² = 4b.

Each sign gives an r-dimensional subspace with quotient ±b/2. Taking r larger than any fixed number of linear constraints leaves nonzero vectors of both signs. This rules out uniform bounded norm or one-sided positivity from symmetry and finitely many subtractions alone. The contrasts are test vectors, not a claim about actual μ.

## Source audit and scope

* [GLn crossing balance](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Integrals.lean#L103) assumes a joint crossing budget before balancing h and its reciprocal. Taking X=n² suggests h=1/n. A transferable target is a simultaneous bound for both signs of the compressed form by C(1/h+hn²). Optimizing a free parameter cannot supply that budget. The contrast example excludes an argument uniform in arbitrary bounded weights.
* [Liu–Sernau comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87) uses a spanning family and an independent lower comparison on the same family. A finite list of exceptional modes cannot suffice for this direct operator. A transfer would need arithmetic restrictions on which contrasts the survivor weights occupy.
* [Alpöge archive, project 14](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/14-l-function-zeros/src/P/ArtinLFunctions/ExplicitFormula/Target.lean#L19) keeps bounded variation and shifted products with their labels. The finite analogue used here is the two decreasing rank functions. Their difference controls adjacent changes while their common offset survives.

These are source comparisons, without certifying or importing any external RH conclusion. Lean checks sector algebra, fixed-site inequalities, step differences, block arithmetic, the telescoping rank inequality and conditional sum budgets. The ordering, projection application, density, subspace argument and asymptotic reductions are hand proofs.

CSV columns give four times each sector with J sign first. Rows b=0 use the ordered exchange above. Positive b is a separate diagnostic swapping the two selected column groups and fixing the selected rows before pairing leftover singles. It uses one site per selected index in a greedy step minor. The ordered variation guarantee is for b=0 only. Direct double sums cross-check n through 2000. At 900 the four contributions are 202, −11, 57 and 6. Even after the second swap, 259 of the total 254 remains in the second-even sum.
