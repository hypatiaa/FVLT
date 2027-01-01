# Active prime twists and the common contribution

[Lean arithmetic](ActiveTwist.lean) · [Nucleus replay](ActiveTwist.log) · [Reproduction](active189.py) · [Exact counts](ActiveTwist.csv) · [Full sum](SignedArc.md) · [Previous partition](Tooth.md)

**Result.** The three twist differences are balanced to arbitrary logarithmic precision on the quadratic scale, even with the moving strip and bounded weights depending on both ranks. This hand estimate controls contrasts. The sum of the three signed classes still needs a power saving. Equal-rank closure retains a large positive population.

## Two different conditions

The motivating Div(720) example has exponent box (4,2,1), rank a+b+c and label b−c modulo three. Its active-band gcd projection can see only 1 and 5. Instead assign the six units modulo nine the labels J(±1)=0, J(±2)=1, J(±4)=2. This choice gives J(xy)=J(x)+J(y) modulo three and labels every eligible prime. Replacing (2,3,5) by (17,7,5) preserves the box and label. Of 142 ordered equal-rank pairs, 50 have zero difference and 46 each have the other two differences. The corresponding shortest paths with unit coordinate moves number 270,232,232. The box illustrates labels only. Repeated prime powers are excluded from the signed band.

On y²+y=x³ over F₂ put P=(0,0), of order three, and let F square the coordinates. Test F(T)=T+jP. Iterating m times on F_(2^m) requires mj=0 modulo three. For j=1 take T=(3,7) in binary polynomial coordinates modulo t³+t+1. The slope to P is 4 and addition gives (5,3)=F(T). Negation handles j=2. These witnesses live over F₈, hence over every extension with 3 dividing m. Each soluble fibre is a translate of the three rational points. Count each underlying ordered pair once, regardless of the number of twists.

The downloaded Ulam.AI exposition *Shtukas over Spec Z*, Definition 5.3 and Proposition 5.4, tests ranks on a fixed reduction under entrywise Frobenius of **every** matrix. In the Alpöge–Anonymous–Claude distribution, project 13, NumberFieldGaussianGeometry/Closed.lean, resRed_7 replaces the reductions, resRed_6 proves the condition for the replacement and resRed_2 starts from existence of an arithmetic geometry.

Here is a concrete test of one proposed encoding. Use the x-coordinate of T as slope, giving the line spanned by (1,3). The row (3,1) kills it. Its Frobenius row (5,1) gives 6, so the ranks are zero and one. The orbit of slopes 3,5,7 spans the full plane once two distinct lines are included. That plane passes the rank test but taking this span alone forgets the original slope. This rules out the single-line encoding, without excluding a richer reduction. No absolute shtuka or correspondence to the band's signed kernel has been constructed.

## Arithmetic test

Use all squarefree x in (n,√3 n] coprime to six. Write r(x)=Ω(x), K=1+1{3n²<2xy≤4n²}. For j=J(y)−J(x) modulo three let C_j sum K at equal rank, and S_j sum K μ(x)μ(y) over all ranks. Then W₀=Σ S_j. Swapping x,y interchanges 1 and 2. Equal ranks give product +1.

| n | sites | C₀ | C₁=C₂ | equal rank | signed other ranks | W₀ |
|---:|---:|---:|---:|---:|---:|---:|
|40|9|31|23|77|−38|39|
|900|201|8508|8484|25476|−25222|254|
|2000|447|40322|40192|120706|−120454|252|
|5000|1117|239578|239276|718130|−718618|−488|
|1048576|233331|8511995018|8511985313|25535965644|−25535991834|−26190|

At 900 the signed totals are (88,83,83). The CSV records every rank gap and twist at seven scales. The code also checks a direct signed prefix computation. Ordered-pair partitioning gives no disjoint matching certificate. No endpoint is spent as a matching credit here.

## Hand proof of uniform contrast control

For any A>0, any coefficients |b(r,s)|≤1, and each j, the sum of K b(r(x),r(y)) restricted to difference j equals one third of the unrestricted sum with error O_A(n²/log^A n). The constant is independent of the coefficients. In particular this applies to equal ranks and to the alternating sign.

Put L=log n, Y=exp(√L). The number of integers up to 2n with all prime factors ≤Y is at most

    (2n)^σ ∏_{p≤Y}(1−p^(−σ))^(−1),   σ=1−1/√L.

For large n the log of the product is O(Σ_{p≤Y}1/p)=O(log L), since p^(1/√L)≤e and Σ 1/p ≤ e log ζ(1+1/log Y) over these primes. This leaves O(n exp(−√L) L^C) sites per row.

Fix x. In each of the two intervals from K, write every remaining y uniquely as mp with p its largest prime, p>Y and p larger than every prime dividing m. For each eligible squarefree m coprime to six, p lies in a single interval with endpoints between Y and 2n/m whenever nonempty. Its coefficient is fixed because r(y)=r(m)+1. The required label selects two of six reduced classes modulo nine.

Use the unconditional fixed-modulus prime number theorem in progressions with error O_B(t/log^B t) for every B (Siegel–Walfisz, e.g. Montgomery and Vaughan, *Multiplicative Number Theory I*, Corollary 11.21, with partial summation). The common main term cancels against one third of all six classes. The two endpoint errors cost O_B(n/(m L^(B/2))). Summing over m costs O(L), then over x costs O(n). Take B=2A+4. No short-interval relative asymptotic is needed.

Moreover C₀≥Σ_{r,j} N_{r,j}² for cell sizes N. There are O(log n) ranks because every active prime is ≥5. There are ≫n sites by expanding μ²(x)=Σ_{d²|x} μ(d) and counting the two reduced residues modulo six for x/d² when (d,6)=1. This yields density (1/3)∏_{p>3}(1−p⁻²)=3/π² with O(√n) counting error. Cauchy gives C₀≫n²/log n, and the contrast theorem gives the same lower order for C₁ and C₂. All three exceed every fixed subquadratic power eventually.

Adding the same value to each S_j leaves every contrast unchanged. Replacing the sign coefficient by +1 preserves the contrast estimate while the total becomes ≥(number of sites)². This control does not obey the Möbius growth law. It shows exactly why the contrast estimate alone cannot exploit that law. The missing estimate concerns the common contribution with the actual alternating coefficient, uniformly O(n^(2−δ)) for some δ>0 as a first milestone, ultimately O(n). No principal window, RH, GRH or assumed cancellation enters the contrast proof.

**Verification scope.** Nucleus checked eight finite arithmetic and algebraic lemmas, including the binary polynomial identities for the witness and rank test. The field interpretation, analytic proof, counting argument and source comparison are hand work. The table is exact Python arithmetic. No new full-sum exponent follows.
