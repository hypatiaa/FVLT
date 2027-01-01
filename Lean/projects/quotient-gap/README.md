# Signed quotient blocks

For q = floor(X/m), the count of integers coprime to six in (q/2,q] is F(q) - F(floor(q/2)). Its centered integer weight R has period twelve. Abel12 proves reflection and summation by parts including both boundaries. Reflect12 isolates the edge of X = K² where q = K − j and j² < q. Only m = K + j can contribute. An odd product there requires an odd quotient, so reflected bins in that strip cannot both carry odd products.

These finite results leave the uniform signed cancellation estimate open. No RH, GRH or principal-window bound is assumed.

With Mathlib on the Lean 4.35.0 search path, run for each module M

    lean -DautoImplicit=false -DwarningAsError=true -o M.olean M.lean
    leanchecker -v M

The adjacent logs give source SHA-256 and axiom reports. The period and reflection checks use an additional import of Abel12.

## The first quotient

Corner03 takes K = floor(sqrt X) at least two. In the first quotient bin the exact restriction is 2de > X. For arbitrary integer weights, the ordered sum is the square of the sum over 2d² > X plus twice the mixed sum over 2d² ≤ X < 2de. Use the positive integers through K coprime to six and the Möbius function for the arithmetic application. This is the coefficient sum before multiplying by R(1) = −9 or by −g(1) = −1. The mixed sum has no proved uniform sign here.

## The moving boundary

Boundary04 proves a finite summation by parts identity, a square completion with an endpoint correction, and two arithmetic bounds. For the first quotient take K = floor √X ≥ 2, h = floor √(X/2), l = floor(X/(2K)), n = h − l. Write P for the Möbius prefix restricted to integers coprime to six. Use A = P(K) − P(h), f(i) = P(l+i) − P(l), g(i) = P(K) − P(min(K, floor(X/(2(l+i))))). Then g(i) counts the signed partners above the moving threshold. The endpoint A − g(n) contains at most two integers by edge_width and may be nonzero. The remaining weighted differences require a signed estimate.

For square cutoffs X = y² the successive high strips telescope. Two iterations at least halve y by nested_half. Consequently a separate uniform bound A² ≪ X^(1/2+ε) would already imply P(y) ≪ y^(1/2+ε) by geometric summation, hence the same bound for M(y) by inclusion-exclusion at 2 and 3. This implication is a hand deduction. No such bound is assumed or obtained here.

## Moving a square cutoff

Insert05 proves Möbius divisor cancellation and finite matrix identities with explicit symmetry and row hypotheses. For w the Möbius function restricted to integers coprime to six, use F(d,e)=w(d)w(e)g(floor(X/(de))), where g(q) counts integers coprime to six in (q/2,q]. A complete row for 2 ≤ d ≤ X/2 sums to zero. Indeed group by n=er in (X/(2d), X/d] with n coprime to six. Each n exceeds one and all its divisors are eligible.

At X=K², inserting row and column K changes the unsigned-in-front matrix total by −w(K)² because the diagonal is shared. The original band is unchanged from X−1 since the entering square and any exiting half-square have zero weight. Thus the old entries change by +w(K)².

More generally let K=floor √X and D=K−a ≥ 1 with a² ≤ K and a ≤ D+1. Enlarge both tables to side max(K,floor(X/(D+1))). All rows above D in the enlargement are complete. By omitted_square, the D-table minus the K-table equals the omitted corner above D on both axes, since products above K on both axes exceed X. By tail_budget this corner has at most 9K entries. If 2(D+1)² > X each nonzero entry has quotient one. This gives an O(√X) truncation error in that range, without settling the retained signed sum. These applications are hand deductions from the finite statements and the original band identity.

## Averaging cutoffs and changing the rectangle

Ramp06 counts how many square tables with sides K−a for 0 ≤ a ≤ H retain a given positive pair. The inner square of side K−H survives every time.

For a different deformation take the first D rows and E = floor(X/(D+1)) columns of the same matrix. In the Lean rectangle sums the indices start at zero, so use F(i+1,j+1) for the arithmetic entry at (i,j). For 1 ≤ D < floor(X/2), moving to D+1 adds one complete row and removes complete columns above B = floor(X/(D+2)). The row index D+1 and each removed column index lie between 2 and floor(X/2). All possible partners are present since j>B implies X/j < D+2. Complete rows and columns sum to zero by the divisor argument above. For X ≥ 9, D=K gives E=K−1 or K. When E=K−1 we have X<K(K+1), so floor(X/K)=K. The missing column K is complete in the square and sums to zero. Thus every such reciprocal rectangle has the original square total. Equivalently at D=1 the first row alone sums to minus the original signed band by divisor inversion. These are hand applications of the finite Lean identities. Counting visits over L ≤ D < U gives an exact average, without any automatic saving in magnitude.

## What complete rows can see in the layer 4 problem

Blind07 concerns the coefficient g(n) counting integers coprime to six in (n/2,n]. For the full WindCap clock n=floor(6x/(de)) with d,e≤floor √(3x), n≥2. At each fixed clock the vector shares one coordinate and a common reflection sign, so its norm is the absolute signed scalar sum. The coefficient vanishes precisely at 2, 3 and 4 in this range. Any changes supported on these clocks disappear from each weighted entry, hence also from every rectangle of those entries.

The abstract example at clocks 5 and 6 refutes a deduction from a zero weighted row alone. Its two signed packets are arbitrary and do not claim to arise from Möbius arithmetic. The interval theorem fixes the exact endpoints for clock 4 in one row. It does not certify any Möbius enumeration. Splitting the row count into b zero-coefficient packets and v others requires all three terms b², v² and 2bv. A wider auxiliary window (n/5,n] has positive counts, but this alone gives no layer bound and changes the weights.

The question whether 4^(j−4) Q_j ≤ Q_4 for every required cutoff and layer remains open.

## Capacity within a layer and across layers

Reserve08 distinguishes a single injection for all heavy layers from one injection per layer. For a stronger clock-respecting test, sort demand copies and supply slots by nonincreasing clock label. The rank theorem proves that matching in order works exactly when any injection respecting the weak label inequality works. A pair touching clocks 2–4 can be tagged low, and each other pair tagged by its larger clock. Mixed pairs count in both orders but each ordered pair receives exactly one tag.

At x = 33017419 the low group is short 588 after assigning every low supply slot. Clocks 5–7 supply 718 and require 268, leaving 450. Including clock 8 raises the net to 623, enough with 35 remaining. No further layer 5 demand occurs above 8 at this cutoff.

At x = 30001000009 two finite enumerations gave Q₄ = 19784312, Q₅ = 2997483, Q₆ = 248395 and Q₇ = 59774. Those last three alone require 19789788 slots. No higher-clock rearrangement can erase the 5476 deficit under one-use pooling. Each separate bill fits. This leaves the uniform per-layer BaseCharge and the existence of a fixed larger reuse cap open.

To reproduce the external counts, take H = floor √(3x), prefix P of Möbius restricted to integers coprime to six. For each such squarefree row d through H and each n from 2 through H, put

    L = max(d, floor(H/d), n, floor(6x/(d(n+1))))
    R = min(H, floor(6x/(dn)))

When R > L count the clock once in layer j if 2^j < |P(R)−P(L)| ≤ 2^(j+1). Sum the square of each row count. An interval of length under 17 cannot matter. The two implementations used quotient grouping with a sieve and direct clock enumeration with trial division. Lean checks the numerical conclusions conditional on these counts. It does not verify the enumeration.

## Reflection and signed row energy

Fold09 proves finite real identities and bounds. Split each axis into nonnegative totals a and b with opposite signs. If each contributing magnitude is at most M, its net square is bounded by M² times the larger sign count squared. Summing these bounds retains orthogonality. The sum and difference channels share a conserved total. Any kernel invariant under a permutation misses the entire difference against that permutation. This explains why a coherent reading can vanish while the full vector has positive energy. Applying these estimates uniformly to the arithmetic population remains open. They leave the ordered pair count unchanged.

## Complementary channels and a center tooth

Comb10 gives an exact correlation threshold for the difference energy. A pair of reflected clock labels with stipulated weights 86 and −86 has zero sum and difference energy 29584. Every gcd kernel at divisors of 1001 misses that signed pair. On a product grid a test of the second coordinate alone annihilates a difference along a permutation of the first. The mixed-share lemma checks the subtraction for two given marginal shares. The three real contrasts conserve energy, and a real center tooth at the carrier phase leaves the quadrature component unchanged. No packet enumeration or uniform analytic estimate is asserted by this module.

## Where two heavy clocks can meet

Axis11 proves a packing bound for endpoints congruent to 1 or 5 modulo 6. More than 2k such endpoints span at least 6k. In a positive quotient cell n this forces 6k n(n+1)d < X. Two distinct clocks with the same reflected axis require a larger clock of at least 36, so axes are distinct when X ≤ 6k · 36 · 37 · d. The squared count in a nonempty row is less than X/(6kd) for positive k and d.

For the signed packet application set X = 6x and 2k = 2^j. Each contributing term has magnitude one, so exceeding the threshold implies the cardinality premise. The module takes these support conditions as hypotheses. The width bound alone gives inverse first power of the threshold and supplies no lower bound on layer 4 stock. Uniform charge remains open.

## Dyadic children and reserve slots

Branch12 separates three issues. Exchanging an endpoint with its smaller positive quotient exits the original strict region. Doubling the numerator labels a fixed endpoint by one of two consecutive child clocks. A large parent forces one child above the half threshold, but a child can overshoot the band. Squaring an injective assignment on one coordinate preserves distinct ordered pairs.

For a single comparison classify ordered pairs by whether both, one or neither of their clocks are in 2–4. Let L, M, H be the three base capacities and A, B, C the corresponding scaled demands. A sufficient condition is H ≥ C + (A−L)₊ + (B−M)₊. The explicit assignment in reserve_injection gives the last class its own block and sends overflows from the first two classes to disjoint blocks in the remaining reserve. This permits different rows between demand and supply. The example checks finite cardinalities only. Neither the arithmetic counts nor uniform sufficiency of the reserve are proved here. The construction treats each layer separately.

## Bounding a whole interval of cutoffs

Cover13 bounds a signed packet by differences of prefix extrema over the two endpoint ranges. A packet wholly inside the base band supplies a guaranteed clock. Every active higher packet must lie among the possible clocks for that layer. Squaring row counts before summing preserves ordered pairs. A lower supply bound and an upper demand bound can therefore certify a cutoff interval, and adjacent certificates can be joined. The module proves these implications. Arithmetic tables and a cover of all positive cutoffs are outside its scope.

## Clock changes at successive cutoffs

Jump14 locates each increase of the quotient with denominator D greater than six. The new quotient times D falls at one of the six positions after 6x. If D is coprime to six, the quotient residue is determined up to sign by the position. All six positions must be considered. At an exit where the new quotient equals the endpoint, coprimality of the endpoint restricts the position to one or five. At a height boundary an old product at most the new height cannot remain slow. New endpoints require independent accounting.

The row change identity and loss bound use the net count change after simultaneous transfers. The signed transfer identity instead concerns two packet values. Neither supplies a uniform estimate for total loss.

## A fixed-cutoff source of base slots

Tail15 isolates the region d² > 2x. Every larger endpoint e with e² ≤ 3x has clock two. At a fixed cutoff in this region and d > 2, visit the active rows in decreasing order. The absolute packet value is the magnitude of the restricted Möbius prefix difference from d to the height. The first value is at most one and successive values change by at most one after removing the row sign. If this walk reaches magnitude 32 it supplies at least sixteen distinct rows in the base band, one diagonal slot per row. Use this lower bound once per walk. Repeated high visits can share the same crossing history.

The Lean module proves the clock and finite walk statements, a conditional comparison after opposite shifts and the exact entry and exit levels for a unit increment. It does not formalize the enumeration of active arithmetic rows or prove the uniform capacity bound.

## Recovering ordered slots from row totals

Walk16 gives a lower bound on the sum of squared clock counts from the total T over D rows. For any integer k it is (2k+1)T − Dk(k+1). For positive D the floor of T/D maximizes this bound. A balanced distribution of integer counts attains it. The rowwise error is (n−k)(n−k−1), so different bins can use different coefficients without losing cross terms within a row. The coefficients can also be fixed before estimating T. This reduces a sufficient supply test to weighted first moments of the base counts. It leaves the weighted supply estimate and higher-layer demand open.

An endpoint has interval support in the quotient constraint as the row varies. Crossing from magnitude at most 16 to above 32 costs a signed jump of at least 17. This does not rule out such jumps.

## Moment17 — what two packet moments can certify

For an integer packet p the quadratic (z−256)(1089−z) at z=p² is positive exactly for 17 ≤ |p| ≤ 32. Its sharp integer maximum is 173460 at |p|=26. The same upper comparison with 173460 times the band indicator allows clipping outside the band under the stated hypotheses. A matching nonnegative four-point probability law supported where a quadratic is nonpositive rules out a positive certificate from its two moments. Existence of such a law is a separate hypothesis. These results supply no uniform count or signed estimate.

## Edge17 — connected edge loads

For a unit-step walk in magnitudes, a paired traversal of the edge i to i+1 contributes the powers of its two endpoints. Relative to the edge 15 to 16 the fourth-power deficit factors as the second-power deficit times 242+i(i+1). Nonnegative integer loads on edges 0 through 14 with upward-closed positive support cannot realize deficits 1512 and 491712 simultaneously. This is a finite obstruction. Deriving the edge loads from any specific packet sequence and extending to moving endpoints are separate obligations.

## Grid18 — shared prefix choices and ordered row capacity

Unit-step prefix walks agree at a chosen grid and therefore lie within two endpoint bounds between grid points. Differences bound the possible packet magnitudes. Certain base clocks and possible demand clocks give a sufficient ordered-pair certificate, retaining mixed clock pairs within each row. For adjacent layers 4 and 5 the row credit inequality improves the pessimistic bound when extra supply or excluded demand is known. A shared binary choice pays at least the smaller total for its two alternatives. These are finite lemmas. Applying the grid and identifying valid credits require separate arithmetic and incidence checks. The uniform base-charge inequality and signed estimate remain open.

## Dual19 — two uncertain cuts

A packet whose two prefix cuts each have two possible values gives a four-entry table of credits. A shift depending on one endpoint can be added to its unary value and subtracted from each corresponding table entry. The integer split preserves the total for every fixed choice, keeps the residual entries nonnegative and preserves a lower floor on the unary values. The sum of minima provides a lower bound even with shared endpoints. Further lemmas locate threshold crossings and give quadratic lower estimates for the smaller of two credits. The arithmetic construction of the tables, their total at all heights and the uniform layer comparison remain separate obligations.

## Mirror21 — joint threshold reflection

For fixed even prefix values, swapping signs inside eligible opposite pairs introduces a shared binary choice at each free odd boundary. Each interval indicator has a two-variable Walsh expansion. When the two intervals in an ordered-pair product use four distinct free cuts, disjointness puts the cuts in a unique order. For a fixed set of four ranks the repeated coefficient has one value, including the factor two for the two orders. Hence there is no cancellation among its copies. This statement assumes common interval coefficient functions and ordered cuts, as specified by quartic_rigidity. Adjacent intervals sharing a boundary contribute to lower degrees. Simultaneous reflection changes odd-degree terms and preserves even-degree terms. A uniform comparison between these contributions remains open. The file proves the finite algebra, not the full arithmetic estimate.

## Exchange21 — matched row changes

Use the three strict exceedance counts above 16, 32 and 64. Successive differences are the layer 4 and layer 5 counts. Their changes give an exact quadratic row margin update. When one row loses one base clock and another moves one higher clock into the base, exact compensation occurs precisely when the first base count is the second base count plus four times the second higher count minus one. The finite injection lemma requires an actual no-reuse assignment. Existence of enough such assignments is open.

## Response21 — adjacent boundary effects

Two adjacent intervals receive a split opposite pair in opposite directions. A difference of squares factors into the change of the indicators and the sum of the two row counts. The single interval response is supported at the two integers around either threshold. At central magnitude 32 or 33 the two indicators respond oppositely, so subtracting four times the second makes their individual weighted changes reinforce. The size five is a difference of weighted indicators before squaring. The full row multipliers still matter.

## Reciprocal22 — width of the transposed packet

Write N = 6x. Exchanging row d and clock n preserves the upper inequality dne ≤ N. For n ≤ d the transposed clock interval lies inside the original interval before any additional masks. If the common upper endpoint r satisfies dnr ≤ N and r ≤ k(d+1), the transposed interval lies in the last k integers through r. Every subset with integer weights of magnitude at most one therefore has absolute signed sum at most k. In particular k = 16 rules out direct supply of a base packet after this exchange. Eligibility of the new row is separate. Compensation across multiple rows and the uniform layer bound remain open.

## Anchor22 — a necessary condition for distinct endpoint assignments

Suppose every higher packet participating in external payments requires its own distinct base endpoint. If t of b higher packets in a row are marked, all four copies of ordered pairs among the unmarked packets must fit inside a squared base count. Thus at least max(0,b − floor(a/2)) packets need marking. Summing these requirements gives a necessary capacity test. This does not cover assignments that attach a single certificate to a group or require only one side of an external pair to be marked.

## Flow23 — signed changes at three thresholds

Within a row, keep a and b completed packets in the two bands. For the current packet, let l, m and h indicate strict exceedance of 16, 32 and 64 in absolute value. Adding this packet changes the row margin by (2a+1)l − (2a+1+4(2b+1))m + 4(2b+1)h. The crossing lemma subtracts two states of that packet with the same completed counts. The collection lemma sums row differences at each endpoint before summing over endpoints. This telescopes from zero without squaring pooled row amplitudes. The identities do not establish a favorable sign or an injection.

## Leakage24 — when a predictor reveals the answer

For completed packets of one row let m indicate absolute signed mass above 32 and h above 64. Let B count packets with m−h=1, and let M sum m. Weight each m by twice the preceding count of such B packets plus one. The forward total equals B² plus the identically weighted h total. Repeating in reverse order and adding gives 2(M−1)B+2M. Given M and both readings, B is uniquely determined unless M=1. This concerns the higher-count part of the middle coefficient alone. It does not infer B from a full mixed coefficient or bound the population.

## Last25 — leave one sign unresolved

Fix each packet sum p before its final unit sign. Magnitudes 18 through 31 guarantee a base hit. A higher hit requires magnitude 32 through 65 before that sign. Both worst cases are attainable for one packet, but their individual choices need not agree at a shared endpoint. The row bound keeps ordered pairs and the diagonal. If g is the guaranteed base count, p the possible higher count, f the guaranteed higher count, and a,b the actual counts, the gain lemma credits each extra base hit by 2g+1 and each avoided higher hit by 4(p+f). Sum credits under each common final sign at an endpoint before taking their minimum. Prefixes are held fixed and may contain other final endpoints. This is a bound on the original assignment, not a simultaneous global sign perturbation. The residual lemma separately records the exact cost of incomplete coverage. No uniform comparison or endpoint assignment is claimed.

## Causal26 — count pairs as each packet finishes

In a fixed row let a and b count earlier completed packets in the absolute signed bands (16,32] and (32,64]. A new hit adds 2a+1 or costs 4(2b+1), counting the diagonal and both orders with each earlier hit exactly once. Group all packets finishing at the same endpoint. Let p and m be the total increments for its two possible unit signs with the actual earlier history fixed. The ledger telescopes the margin, and the certificate bounds its increase below by the sum of the smaller grouped increments. The sharing identity measures the exact saving when two differences oppose. The lemmas assume the indicated steps and unit signs. They do not prove the arithmetic identification, a uniform nonnegative minimum sum, an endpoint matching or a signed remainder estimate.

## Strip27 — products that finish at the same endpoint

Let N be the numerator and h the next eligible endpoint after e. If the quotient at e is n, it drops by h precisely when the product dn lies in (floor(N/h), floor(N/e)]. A strip of width at most one admits at most one product. Inside any finite group of signed differences, combining them before taking absolute values saves twice the smaller of the positive and negative masses. Apply this first within each product and then across products ending together. The fringe inequality constrains the extra signed sum needed for two nested prefixes to reach different magnitudes. These identities give no uniform lower bound on either mass and leave the signed remainder open.

## Vernier interference across removal depths

**Open question.** Can the true Möbius signs on integers coprime to six provide uniformly bounded capacity for the signed interactions without using an endpoint twice? None of the five modules assumes the principal window, RH or GRH. The arguments concern a specified upper interval. Independent cancellation for the full population remains open.

Read [VernierBridge](VernierBridge.lean) for the finite energy comparison and conditional slot argument. In [UpperRegion](UpperRegion.lean) at x = 48n² the triangle 7n < d < e ≤ 8n already has a constant kernel. Giving that triangle its own uniform linear upper budget would imply square-root control of all partial sums of bounded coefficients for which the budget holds. The neighboring region can still interfere with it.

[SurvivorBand](SurvivorBand.lean) takes integer x ≥ 3 and the interval √x < d ≤ √(3x). The pair weight is 1 plus the indicator of 3x/2 < de ≤ 2x. Under the stated balance, prefix and disjointness conditions the absolute internal cost across the removal passes is at most twice the interval size. The terminal triangle plus its ledger of signed interactions remains to be bounded. [ReciprocalCuts](ReciprocalCuts.lean) proves a factor-three estimate for the squared readings using a supplied envelope at the distinct raw cuts for eligible support and x ≥ 289. This does not bound the envelope.

[Rectangles](Rectangles.lean) proves that disjoint sets of endpoints covering absolute charges at rate C suffice to bound the total magnitude by C√(3x). With constructed signs at x = 10000n² the total n(n−3)/2 rules out a geometry-only argument. This family is not asserted to have Möbius signs. The numerical examples at 1296 and 1440 verify the stated arithmetic on literal inputs. Neither the derivation of those inputs from a sieve nor an all-cutoff capacity assertion is certified by these examples.

### Replay

With Lean 4.35.0 and Mathlib available, run from this directory in a clean build environment.

```sh
set -eu
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in VernierBridge UpperRegion SurvivorBand ReciprocalCuts Rectangles
do
  lean -j2 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
```

The five adjacent logs include source hashes, reports for all 52 theorems and kernel replay results. SurvivorBand imports UpperRegion. ReciprocalCuts and Rectangles each import SurvivorBand.

## Radical addresses and exact rounding

[ChannelAlignment](ChannelAlignment.lean) · [Kernel replay](ChannelAlignment.log) · [Boundary comparison](../rule30-phase/README.md)

For squarefree a and b the product of the Möbius signs equals the Liouville value of ab. In the product band (3x/2, 2x], a coprime pair has squarefree product m. Every positive product with the same radical is a multiple of m. The upper cutoff excludes all larger multiples. Consequently all pairs of squarefree factors at this address have the same sign. This argument leaves the interaction among other addresses open. The numerical witness checks products, gcds, endpoint distinctness, inequalities and a displayed parity identity only.

For upper and lower readings a and b and terminal term t, define the saving as |a|+|b|+|t|−|a−b+t|. The prefixTest theorem characterizes the three-unit budget on any finite set of merges. The savings must cover the excess of the separate magnitudes over three times the owner count, including the rounding cost (−|a−b+t|) mod 3 at each step. This equivalence does not supply enough savings or prove that all prefixes satisfy it.

The sieveLower lemma derives a lower count under explicit coverage and exclusion bounds. Its hypotheses are not established here. For replay use the Lean 4.35.0 commands above with m=ChannelAlignment.

## Complementary radical phases

[ComplementPhase](ComplementPhase.lean) · [Kernel replay](ComplementPhase.log)

For a squarefree shell Q and a product m = de, write s = gcd(m,Q), t = Q/s and u = m/s. The factor u may still contain primes dividing Q. The module defines the reading value(s,t) = φ(s)λ(t), using the squarefree Ramanujan formula. It proves an identity for these defined readings. It does not derive the formula from an exponential sum.

For squarefree endpoints in two pairs with products su and tv, the product of the four Möbius signs is λ(st)λ(uv). When the shell has an odd number of prime factors and u = v, the two arithmetic signs cancel. The corresponding shell readings can have unequal magnitudes. With different remaining factors even the arithmetic signs can reinforce if λ(uv) = −1.

An exact match requires both su and tu to lie in (3x/2, 2x]. This forces 3t < 4s and 3s < 4t. Shell 385 admits no such split. For 1085 only 31 and 35 are possible up to reversal. These restrictions do not guarantee that the required pairs occur in the population or that enough can be assigned without endpoint reuse. Independent cancellation remains open.

The nine results use Mathlib with Lean 4.35.0. Run the replay commands above with m=ComplementPhase.

## Recovering the residual Liouville sign

[ResidualPhase](ResidualPhase.lean) · [Kernel replay](ResidualPhase.log)

Take positive squarefree endpoints d and e, and a shell Q made of three distinct primes. Let s = gcd(de,Q), u = de/s, a = gcd(d,Q), b = gcd(e,Q), h = gcd(a,b), r = d/a and t = e/b. Because Q is squarefree, s is the least common multiple of a and b. Thus ab = sh and u = hrt. The algebra in retained takes the product equations as hypotheses. It keeps the shared factor h, whose Liouville sign would otherwise be lost.

The three prime membership bits of s together with the sign of λ(u) determine μ(d)μ(e) = λ(s)λ(u). Changing one membership bit while keeping the others fixed reverses the sign, as does changing the residual sign alone. These rules do not guarantee that the required opposite term occurs.

In classHall, each interaction term belongs to a class with a common set of possible partners. Testing all sets of classes suffices for the injective assignment of terms. The deficit variant gives one global pool of k auxiliary slots. Each miss on the smaller side contributes two unmatched terms beyond the original imbalance. Different terms may still involve the same arithmetic endpoint. Distinct endpoint retirement requires a separate argument, and the uniform cancellation estimate remains open.

Run the Lean 4.35.0 replay commands above with m=ResidualPhase.

## Depth imbalance between square cutoffs

[DepthImbalance](DepthImbalance.lean) · [Kernel replay](DepthImbalance.log)

For n² ≤ x < (n+1)² let H = ⌊√(3x)⌋ and M = H − n. The upper endpoint advances by at most two from its value at n², so at most one new odd site enters. If one signed list extends the other by a final entry, synchronized removal of adjacent opposite signs preserves this relation through every pass. The longer side can change.

In the upper product band a fixed row changes by at most seven under motion of the two cutoffs. At fixed support limit H this costs at most 7M. A change at a single final site under the stated zero-tail condition costs at most 2M. The transport bound is 9M.

To interpret the scalar comparisons, let B denote the full extra band, I its within-removal-layer contribution, T the survivors’ extra band and C their constant triangle. In the removal accounting the mixed imbalance summed over depths is B − T − I. Adding the surviving contribution T + C gives B − I + C. The drift and jointDrift lemmas bound changes of these expressions by 22M and 14M respectively under their explicit component bounds. Those lemmas take the component bounds as inputs.

The generic squareReduction theorem assumes a motion estimate and a bound at every positive square. It does not establish the bound at squares. The ownerIff equivalence is for an unrestricted pool of signed integer payments against one net balance. It does not require prefix availability or incidence with a charged interaction. The uniform cancellation problem remains open.

Run the Lean 4.35.0 replay commands above with m=DepthImbalance.

## The correction at square cutoffs

[SquareOffset](SquareOffset.lean) · [Kernel replay](SquareOffset.log)

At x = n², let B be the signed sum over distinct unordered pairs with 3n²/2 < de ≤ 2n². Classify each site by whether its square is below or at the lower edge, inside this band, or above it. Every middle pair contributes. Pairs wholly in either outer interval contribute nothing. Write X for the signed contribution across the three intervals and u for the signed sum in the middle.

For integer coefficients of magnitude at most one, k is the sum of the middle squares, equivalently the number of nonzero middle coefficients. Write m for the magnitude of the total signed sum. When opposite unit signs have been exhausted in pairs, m counts the remaining signs. With C = m(m−1)/2 and W = 2X + m² + u² the exact identity is

    2(B+C) = W − (k+m).

The correction is bounded by twice the size of the support set. The sameOwners lemma transfers an unrestricted signed payment assignment between the two balances in either direction. It keeps one entry per site with up to two extra units of capacity per site. It assumes a funded balance and imposes no prefix or incidence restrictions.

If |B+C| ≤ A and m²+u² > 2A+k+m, then X must be negative. A uniform bound at squares is still open. The example at n = 66 checks a band sum of 14 and a signed total of −8 on literal signed inputs. Their arithmetic provenance is a separate sieve calculation.

Run the Lean 4.35.0 replay commands above with m=SquareOffset.

## Signed gaps and the phase response

[CrossingPhase](CrossingPhase.lean) · [Kernel replay](CrossingPhase.log)

At x = n² take r active sites with unit signs and k active middle sites. For each pair d < e use its signed product multiplied by one plus the indicator of 3n²/2 < de ≤ 2n². Write V for this full upper-pair sum, including the constant contribution. The square expression from SquareOffset is W = 2X + m² + u² = (r + k) + 2V. This uses the two off-diagonal square expansions. The target lemma takes the equality as a hypothesis.

For each positive gap g = e − d, sum the pair contributions at that gap. Keep multiples of q and pass to qp. A gap leaves when q divides it but qp does not. It cannot return at any later multiple. For a prime step p such as two or three the defined weights are the Ramanujan values on g/q. The response equals p times the new mass minus the old mass. The finite identities use the stated weights. Starting at one with final modulus above all gaps counts each gap once.

Count the diagonal and each doubled signed group separately. A charge b uses ⌈|b|/6⌉ slots. Consecutive disjoint slot intervals assign each pooled owner at most once. No incidence condition is imposed. The certificate assumes that the sum of rounded requirements fits the available pool. It does not establish this arithmetic hypothesis uniformly.

At n = 66 the supplied charges 20, 52, 12 and 12 total 96 but separately require 17 slots. At n = 36 the supplied magnitude 49 already exceeds 48. Lean verifies the displayed numerical comparisons only. Their arithmetic provenance is separate. The uniform cancellation question remains open.

Run the Lean 4.35.0 replay commands above with m=CrossingPhase.

## Joint refinement at conductors two, three and six

[JointRefinement](JointRefinement.lean) · [Kernel replay](JointRefinement.log)

Group the current signed mass by the six residue classes of the gap divided by q. Summing the four responses at 1, 2, 3 and 6 gives six times the mass retained at 6q. On arbitrary signed packets no universal decoder can recover this joint mass from the first three responses alone. The net signed change is the same in either prime order.

Even the four responses leave deeper costs undetermined. Two explicit splits have the same packet responses and later costs four and three. A separate numerical check illustrates how paying less for the first step can lead to a larger total. Lean verifies the literal examples. Arithmetic provenance is separate.

A pooled owner pays for three units of undoubled mass, hence six after doubling. Each step spends an interval of the remaining reserve. Successive intervals are disjoint and a direct joint step can cost less than two separate steps. No incidence condition is imposed.

The conditional certificate starts at modulus two. It assumes a fitting move by a factor of two, three or six at every admissible nonterminal modulus, eventual zero mass, the decomposition W = D + 2A(2) and enough initial room for the reserve and D. Under these hypotheses |W| ≤ 6n. Uniform arithmetic viability remains open.

Run the Lean 4.35.0 replay commands above with m=JointRefinement.

## Carrying unused capacity between refinements

[CarryForward](CarryForward.lean) · [Kernel replay](CarryForward.log)

A leg with undoubled signed bill b spends ceil(|b|/3) owner slots. Its floor is the minimum number of owners to retain after that step. The initial capacity needed by a route is the largest cumulative fee plus the corresponding floor over all prefixes, with zero for the empty route. Each leg uses a separate interval of the owner list. No incidence condition is imposed.

For multipliers 2, 3 and 6, the charge of moving from q to t is the fee for A(q) − A(t) plus the larger of the floor at t and the proposed continuation cost P(t). The optimum theorem identifies the minimum starting budget under the stated Bellman bounds, attainability and terminal conditions.

When every floor is at most n, existence of admissible routes with peak O(n) is equivalent to existence of routes with total fees O(n). The constant in the reverse direction can increase by one. This comparison does not establish either estimate.

The final certificate assumes a funded continuation from 2, terminal vanishing of mass and potential, the identity W = D + 2A(2), and a pool of at most n owners. Then |W| ≤ 6n. The uniform arithmetic bound for actual Möbius weights remains open.

Run the Lean 4.35.0 replay commands above with m=CarryForward.

## Total variation of phase refinements

[PhaseVariation](PhaseVariation.lean) · [Kernel replay](PhaseVariation.log)

Each step charges the signed change in live mass between q and its refinement. The variation V sums the magnitudes of these changes. For a path from two ending at zero mass, V is |A(2)| plus twice the smaller of the positive and negative totals. With W = D + 2A(2), this gives 2V = |W − D| plus four times that smaller total. Even when A(2) vanishes, the four supplied readings in forced900 require variation at least 100 for any completing path starting with 2, 3 or 6. The provenance of those readings is computational.

Separate blocks allocate three undoubled units per owner. Rounding adds at most two such units per bill beyond the variation. A bound of six times n on |W| follows under the stated decomposition, budget and size hypotheses.

There is a uniform late estimate. On any subset of the integers in (n, floor(√(3n²))], once six times q reaches the interval width, at most five larger partners per endpoint have gap divisible by q. If the pair weights have magnitude at most two, all further refinements together have variation at most 10n. This controls the late contribution independently of the number of further steps. The bound concerns variation before rounding. The earlier part of the route and the full uniform funding estimate remain open.

Run the Lean 4.35.0 replay commands above with m=PhaseVariation.

## Eisenstein coordinates at conductor six

[EisensteinSix](EisensteinSix.lean) · [Kernel replay](EisensteinSix.log)

For ζ² = ζ − 1 the norm of x + yζ is x² + xy + y². Rotation and reflection preserve this norm. Any relabeling of the six residues that preserves every pair response is a rotation or a reflection. Fixing zero leaves identity and negation.

Within a class of signed unit weights, the constant part of the conductor-six pair response is the norm of the vector sum minus the class size. Let E sum these norms, r count the sites and T record the extra Vernier band response. Writing A, B, C and D for live mass at q, 2q, 3q and 6q, the budget identity assumes 6D − 3C − 2B + A = E − r + T. Under that hypothesis it gives an exact condition for bounding |A − D|.

The supplied readings 5, 13, −33 and −13 give a zero joint response with a nonzero joint bill of 18. The link to the n = 430 experiment is computational. Synthetic equal bins can hide arbitrarily large costs from the three nonconstant responses. This construction does not assert realizability with Möbius weights. The uniform estimate for the early refinements remains open.

Run the Lean 4.35.0 replay commands above with m=EisensteinSix.

### Exceptional pentad and hidden mass

[Lean](ExceptionalPentad.lean) · [Nucleus kernel replay](ExceptionalPentad.log) · [finite arithmetic check](pentad_check.py)

The five exceptional matchings of six seats each give three two-label outer cells on the ten distinct X(5) triangle products. The fifteen cells include two disjoint five-cycles on the labels. Alternating adjacent sums around either cycle recovers twice the starting value. This recovers information while reading each endpoint twice. For a disjoint charge use just one of six perfect matchings, each taking one cell per exceptional matching.

For n = 40,000,000 and q = 2 the script relabels the six seats by primes 337,349,373,397,409,421. Each selected triple product e is paired with its own smaller squarefree d with three prime factors. All twenty endpoints are distinct, coprime to six and in (n,√3 n]. For ζ = exp(πi/3) use the coefficient of ζ in μ(d)μ(e)(1+b)ζ^((e−d)/2), where b indicates 3n² < 2de ≤ 4n². All ten coefficients are positive, eight ones and two twos. Every allowed matching preserves +12 with no internal cancellation. This constructed packet tests a local sign implication only. It is neither a canonical partition nor a full cutoff counterexample.

Lean proves the two named cycle implications, sign and regrouping identities, and the bound n for weights of magnitude at most two with an injective assignment of both ends into n slots. The script independently checks incidence and arithmetic. Neither the full population nor the variation over successive refinements has such an assignment here. The uniform estimate remains open. No principal window, RH or GRH input is used.

### Profile interference at square cutoffs

[Lean](ProfileInterference.lean) · [Nucleus replay](ProfileInterference.log) · [full population test](profile_check.py) · [measurements](profile.csv)

At x=n² use all squarefree d coprime to 6 in (n,√3 n]. For this population the sorted multiplicity profile consists of k ones. The sign is (−1)^k. Put K(d,e)=1+[3n²<2de≤4n²]. The target W is the ordered sum of μ(d)μ(e)K(d,e), including the diagonal. This is the earlier m²+u²+2X. The goal |W|=O(n) remains open, independently of the principal window, RH and GRH.

Within a profile every entry reinforces. Between profiles, equal parities reinforce and different parities subtract. Each d owns one row, and each row is assigned to its profile once. Column values are observations, never a second supply of owners. Grouping rows gives an exact accounting identity, not a proof that a linear absolute budget holds.

#### A disjoint arithmetic pairing

Take squarefree k coprime to 6·95·101 with both endpoints in range. Since 95=5·19 and 101 is prime, μ(95k)=μ(k) and μ(101k)=−μ(k). These endpoint pairs are disjoint: the first side is divisible by five and the second is not, and each multiplier is injective. For a fixed column e the contribution is μ(k)μ(e)(K(95k,e)−K(101k,e)). Only rows straddling a band boundary survive, at unit cost per such column. Summing the surviving strips and the unused rows uniformly remains necessary. At n=2,000,000 there are 3,155 pairs, with signed row contribution −11,428 and remainder −29,150.

#### Why even region-by-profile counts are insufficient

The following is an elementary argument about counterfactual label placements. It does not assign alternative Möbius values to the true arithmetic population for the purpose of proving or disproving the target.

Keep each actual position and the full profile histogram separately in the low, middle and high regions divided at √(3/2)n and √2 n. Take m slots in each of four intervals, in units of n, open left and closed right:

    A=(1.04,1.08]  B=(1.20,1.22]  C=(1.46,1.50]  D=(1.68,1.72].

There are linearly many eligible slots in each interval. In an interval of length L the count coprime to six is L/3+O(1). Excluding all multiples of j² for j≥5 loses at most L/4+O(√n) by the integral bound on the tail of the sum of inverse squares. Both signs also have linear supply separately in the low and high regions. Use the pairs 95k,101k with k/n in (1/95,1.22/101] or (1.42/95,1.72/101], respectively. Each interval has positive length. Coprimality to 6·95·101 leaves density (1/3)(4/5)(18/19)(100/101)>1/6 by periodic counting. Removing multiples of j² for j≥7 costs at most 1/6 of the length plus O(√n). This leaves a positive linear count of squarefree k in both intervals.

Thus one can take m proportional to n. Place signs x,−x,y,−y on the four blocks. Swap whole labels between A and B or C and D to change x or y, leaving all other positions fixed. Each assignment uses each label exactly once. The cross kernel from A,B to C,D has rows (2,2),(2,1). Both orders contribute −2m²xy. Everything else is constant or linear in x,y. The mixed difference of W across four alternatives is −8m², so some absolute value is at least 2m². Therefore no bound valid for all placements consistent with these regional profile counts can be O(n). The four alternatives are separate tests, never added as resources.

#### Evidence boundary

Lean checks sign and pairing identities, the finite row partition, the conditional budget, the kernel rectangle, the mixed difference and its lower bound, and a separate minority bound. The interval supply and assembly argument above is on paper. Python independently evaluates the full signed matrix by exact integer range sums. The last four placement columns pp, pm, mp, mm in the control experiment are synthetic. With n=2,000,000 the actual within total +91,275,859,372 and between total −91,275,899,950 leave −40,578. At n=1,000,000 the actual total is −115,046. No extrapolation from these samples is used.

### Nearby multipliers and Möbius polynomial thresholds

[Lean](NearbyMultipliers.lean) · [Nucleus replay](NearbyMultipliers.log) · [Imported D56Coupling](../signed-orders/D56Coupling.lean) · [Graph and transport](nearby_check.py) · [Measurements](nearby.csv) · [Additional cut tests](stress.py) · [108 cutoffs](stress.csv)

**Open.** At x=n² the target is |W|=O(n) uniformly. No principal-window estimate, RH or GRH is used. This checks two different pairing rules. The full small-multiplier graph cannot cover primes. The broader construction matches nearby rows after observing their values. Its uniform cost is unknown.

#### Finite polynomial bridge

Write H=floor(√3 n). Use the squarefree sites coprime to six in (n,H]. Let U(t) be the μ prefix coprime to six. Let P(t) sum μ(j) over 1 ≤ j ≤ t with 3 not dividing j. This is the integer coefficient sum of the [Möbius polynomial](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/CountZDetect.lean#L20-L40) at s=0 with the principal character mod 3. This algebraic specialization is separate from invoking a principal-window bound. Lean starts with the integer sum and imports D56Coupling. It checks

    P(t) = V(t) = U(t) − U(floor(t/2))
    U(t) = Σ_{0≤i<j} P(floor(t/2^i))   when 2^j > t.

Set F(d)=U(H)−U(n)+U(min(H,floor(2n²/d)))−U(max(n,floor(3n²/(2d)))). These are the clipped endpoints of the extra product band. W=Σ μ(d)F(d), including diagonal and both orders. Opposite endpoints d=ak and e=bk pay μ(d)(F(d)−F(e)). Only the two strips at the moving boundaries survive. The node's length bound alone gives no useful strip estimate.

#### Shared factors and nonreuse

Use the ratio cap max(d,e)/min(d,e) ≤ 101/95. Reduce by k=gcd(d,e). For k>1 a prime endpoint forces its multiplier to be one. The ratio cap forces the other multiplier to be one too. Therefore no prime endpoint has a distinct partner under this rule, even without a multiplier cap. This obstructs coverage, not signed compensation among the leftovers.

At n=2,000,000 the full population has 445,032 rows including 98,881 primes. With reduced multipliers at most 101 the maximum matching has 28,345 pairs. Raising the cap to 1,001 gives 86,840 pairs and 271,352 singles. For each graph the script constructs a matching and a vertex cover of equal size, checks every edge and uses each row at most once. Its absolute cost is for one maximum matching, not a cost minimum.

#### A sufficient estimate allowing k=1

Group rows by floor(16(d−n)/n). Within a bin the ratio cap holds. Sort the positive and negative Möbius lists separately by F, padding the smaller side with zeros. Pair in order. A dummy partner pays the entire unmatched row. Distinct rows are charged once even though their values read the common population. No owner is used twice. No claim of an online search rule is made.

For each bin b and integer cut t put Δ(b,t) equal to the difference between the two padded counts at levels ≤ t. The signed charge is minus the sum of the imbalances. Each pair pays one per threshold crossed. At a fixed cut, both sorted lists have an initial segment below that cut, so crossings go only one way. This attains the lower bound for that cut for every matching of these lists. Thus the cost is optimal within these bins and equals

    L(n) = Σ_b Σ_t |Δ(b,t)|,     |W| ≤ L(n).

Lean checks the finite identities including the conditional cut certificate, the signed transfer and the uncrossing inequality. The concrete sorted-list construction, graph cover checks and data are separate. The global unrestricted sort in the CSV may violate the ratio cap and is only a lower benchmark.

At n=2,000,000 the local sort gives 221,716 pairs (15,192 with k>1), 1,600 singles, L=439,304 and W=−40,578. The extra 108 deterministic tests have median L/n about 0.272 and maximum 0.897. The original n=1,000 test gives 1.202. These samples do not prove a constant. The missing analytic estimate is uniform L(n)=O(n), sufficient but potentially stronger than the signed target. One possible split is to bound total level width and average absolute cut imbalance each by O(√n). These are unproved diagnostics. Prefix magnitudes alone could already require deep cancellation. A bound on the integrated imbalance directly would avoid demanding worst-case bounds at every level.

Run nearby_check.py and stress.py with Python, NumPy and SciPy. The graph algorithm may choose a different maximum matching among ties. For Lean on Nucleus, compile D56Coupling.lean from signed-orders first, then NearbyMultipliers.lean with the directory of its dependency on LEAN_PATH.

### Threshold overlap in the Möbius polynomial band

[Lean](ThresholdOverlap.lean) · [Nucleus replay](ThresholdOverlap.log) · [Python and NumPy](overlap_check.py) · [Measurements](overlap.csv)

The uniform linear estimate remains open. The following sufficient test allows reinforcement between rows. It uses no principal window, RH or GRH.

For positive n put H = floor(sqrt(3n²)) and let U(t) sum μ up to t on integers coprime to 6. Use every squarefree d in (n,H] coprime to 6, once, in bin floor(16(d−n)/n). The response from the preceding polynomial band is

    F(d) = U(H) − U(n) + U(min(H, floor(2n²/d))) − U(max(n, floor(3n²/(2d)))).

Within each bin take integer cuts t from the minimum of zero and all responses up to but excluding their maximum with zero. Write T for the total number of cuts across bins. At each cut form Δ = Σ μ(d)([F(d) ≤ t] − [0 ≤ t]) over that bin. Then W = −Σ Δ and L = Σ |Δ|. To realize L, sort the positive and negative Möbius lists of responses separately within each bin and pad the shorter list with zeros. At every cut the ordered pairs cross in just one direction and their crossing count equals |Δ|. Summing distances therefore charges every real endpoint exactly once, including unmatched rows. This permits shared multiplier 1.

Squaring gives E = Σ Δ² = D + X_cut, where D = Σ |F(d)|. Each row pulse has squared sum |F(d)|. Two pulses on opposite sides of zero have disjoint support. Otherwise they overlap for the smaller absolute response. Hence

    X_cut = Σ μ(d) μ(e) (|F(d)| + |F(e)| − |F(d) − F(e)|)

over d < e in the same bin. These products measure interference. Only the sorted matching spends endpoints. Cauchy over the disjoint bin and cut indices gives |W| ≤ L ≤ min(D, sqrt(T E)). Thus T E = O(n²) suffices.

At n = 41 the pair 59 and 61 has signs −1 and responses −7. It contributes +14, raising E from 65 to 79. At n = 2,000,000 the aggregate cross term is −48,885,582 and L = 439,304. Of 2,119 cutoffs in the CSV, 658 reinforce, 1,415 suppress and 46 have zero cross term. The frozen control changes the assignment of signs while preserving counts and levels.

Two sufficient inequalities selected after inspection are X_cut ≤ 2D and T D ≤ 6n². Together they imply L ≤ sqrt(18)n ≤ 5n. Both hold in the CSV. Running the script without arguments reproduces the CSV. The separate --short scan tests only E ≤ 3D through n = 30,000. Its largest ratio for D positive is 119050/47804 at n = 12,397, with L = 4,862. These constants are provisional. Neither inequality is necessary for linear cost.

Lean checks the finite pulse and energy algebra, explicit small witness calculations and conditional budgets. The arithmetic scans and matching replay are separate computational evidence. A uniform arithmetic proof of the budget or direct control of L is still needed.

### Conductor-six Vernier channels and signed divisor shifts

[Lean](VernierBudget.lean) · [Nucleus replay](VernierBudget.log) · [Reproduction](budget_check.py) · [Ten cutoffs](budget.csv)

Use the preceding threshold definitions. The global question X_cut ≤ 2D, equivalently E ≤ 3D, remains open independently of the principal window, RH and GRH.

On each bin and cut split Δ into A and B from residues 1 and 5 modulo 6. For ζ = exp(πi/3), set V = Σ |ζA + ζ⁻¹B|² = Σ(A² − AB + B²), S = Σ(A−B)², I = Σ(A²+B²) and C = 2ΣAB. Then

    E = I + C = 4V − 3S
    E ≤ 3D  iff  4V ≤ 3(D+S).

At n = 16,069, I exceeds 2D by 424 while C = −25,070. Requiring separate caps on the channels can discard useful interference. At n = 41 the only nonzero aggregate positive-lag overlap contribution is +14 at shift 2, ruling out exact off-peak cancellation for this family of cut signals.

#### What the address retains

The complete squarefree support gives μ(d)μ(e) by parity of its Hamming distance. Any encoding whose distances are all even loses that readout if only encoded distance parity is retained. Other decoders remain possible.

At n = 193, endpoints 317 and 323 agree in bin 10, residue 5 and all six divisibility bits through 13. They have opposite signs. Their levels agree because the extra strip (230,235] has only 233 and 235 coprime to six, with opposite signs. Lean proves cancellation for every common function of the level, using the actual prefix. The script also checks the level is −4. Any function of the projected key alone misses the sign on at least one endpoint.

Match opposite signs within each identical bin and level first. Remove the minimum of the two multiplicities from each side, leaving disjoint unpaired lists for the ordered matching. This preserves all Δ. If P sums absolute heights once per removed pair and R is the remaining absolute mass, then D = R + 2P. The exact test becomes E − 3R ≤ 6P. At n = 2,000,000 this removes 207,434 disjoint pairs with P = 53,008,809. No phase or shift computation creates extra matching credits.

#### A quantitative translation test

Inspired by the trivial-stabilizer condition in [GLn Code.Faithful](https://github.com/constantterm/gln/blob/main/GaussianModel/Foundations/Defs/Code.lean), consider the four variable bits for 5,7,11,13. Coprimality fixes the other two. For each bin and cut, let f(g) sum the signed pulses at address g in the binary four-cube. Include all empty addresses with value zero. Sum over bins and cuts in each formula.

    Q = Σ Σ_g f(g)²
    Z(h) = Σ Σ_g (f(g XOR h) − f(g))²
    Z = Σ_h Z(h) = 32Q − 2E
    E ≤ 3D  iff  Z ≥ 32Q − 6D.

As h varies, each g reaches every address exactly once. Lean verifies the ordered-pair identity on sixteen values and the algebraic test. The finite translation experiment makes no claim to instantiate the GLn flow or its analytic hypotheses.

At n = 145, bin 5 has four primes 191,193,197,199 at levels −10,−10,−12,−12. All share the zero address. Each nonzero shift gives Z(h) = 336, so the local Z is 5,040 against a requirement of 5,112. Despite a trivial stabilizer, E_bin = 168 exceeds 3D_bin = 132. Globally E = 560 and 3D = 1,104. Thus a binwise argument fails. The open issue is a quantitative estimate across bins.

Run budget_check.py with NumPy alongside overlap_check.py. The CSV gives unsigned histogram period counts, signed shift minima and defects, and the sum and maximum of positive local excesses. Shift bit zero corresponds to 5. The finite data, incidence checks and matching counts are computational. The Lean theorem overdraw verifies the supplied local pattern numerically.

### Golay tetrads and the missing signed product

[Lean](GolayShift.lean) · [Nucleus replay](GolayShift.log) · [Reproduction](golay_check.py) · [Measurements](golay.csv)

Unsigned code geometry alone cannot force Z ≥ 32Q − 6D. The uniform inequality for the actual Möbius population remains open. No principal window, RH or GRH enters the test.

#### One explicit lift

Use the four divisibility bits on 5, 7, 11 and 13. In the six-column Miracle Octad Generator, fill the corresponding tetrads, use the first column for their parity and leave the second empty. These guards are a choice of encoding. The two original divisibility bits are fixed by coprimality. Every selected column contains all four field elements with sum zero. Thus the hexacode label is the zero word, every column has even parity, and the top row has even parity. This tests the full-tetrad subcode only. It does not certify a unique lift or use nonzero hexacode labels.

The map is injective and XOR-linear. Ten nonzero shifts have weight 8 and five have weight 16. Summing the two shift shells gives the original Z because every shift is still included exactly once. Changing the metric without proving a comparison would change the test.

#### A separating control

Keep every endpoint, bin, address and response level fixed. Multiply the outer Möbius sign by the parity character of the four active bits. This changes the sign on odd addresses, leaving D and Q unchanged. It is a control with frozen responses, not another evaluation of the original Möbius sum. For squarefree d the new sign equals μ(d / gcd(d,5005)), since the omitted prime factors are precisely the active bits.

At n = 145, all 32 endpoints are distinct and the parity twist aligns every sign at −1. D = 368, Q = 690, 3D = 1104 and the required shift sum is 19872.

| Sign rule | E | Z | Z less threshold |
| --- | ---: | ---: | ---: |
| Original Möbius | 560 | 20960 | +1088 |
| Parity twist | 1108 | 19864 | −8 |

The Lean file checks the column arithmetic, population and exclusion lists, actual Möbius signs, explicit responses, energies and comparison. The interpretation via the MOG parity rules and the preceding shift identity is given here. The two sign rules are separate evaluations. Neither supplies endpoints to the other. The original ordered matching is unchanged.

#### What arithmetic still has to supply

Let A and B be the signed cut totals on even and odd addresses, respectively. Sum over all bins and cuts. Write C = Σ AB and Eₚ = Σ(A−B)². Then

    E = Eₚ + 4C
    Z ≥ 32Q − 6D  iff  4C ≤ 3D − Eₚ.

At 145 the product C is −137. At 2,000,000 it is −147,305,036. Run golay_check.py alongside overlap_check.py. The script aggregates the original signed cut vectors into a Gram matrix and compares all 16 Walsh characters and all 32,768 global address sign choices modulo simultaneous negation. It replays the original matching and checks the two shell totals. The parity twist attains the maximum, allowing ties, at all ten previously selected cutoffs. This exploratory finding provides no uniform bound on C. Even a maximum theorem alone would give no required numerical margin.

**Follow-up counterexample to universal maximality.** At n = 40 the only bin with two rows contains 65 and 67 at height 8 with opposite signs. Both addresses have even parity. Flipping just the 5 bit makes them reinforce, raising energy from 51 to 83. The parity twist leaves it at 51. Thus the parity choice need not maximize energy. Both values satisfy the budget of 201. This extra row is a computational control, outside the original ten and outside the Lean witness at 145.

### Opposite parity forces separated rough cofactors

[Lean](RoughParity.lean) · [Nucleus replay](RoughParity.log) · [Reproduction](rough_check.py) · [Eleven cutoffs](rough.csv)

For each surviving squarefree endpoint d coprime to six write d = ar with a = gcd(d,5005). The residual r has no prime factor through 13. Split the signed threshold totals into A and B by even and odd support size of a. Put C = Σ AB. The target 4C ≤ 3D − E_parity, equivalently E ≤ 3D, remains open. No principal window, RH or GRH is used.

For opposite parities, take the smaller active divisor a and larger b. Enumerating the divisors gives b/a ≥ 35/13. Two endpoints ar and bs in the full band differ by a ratio less than √3, so r/s > 3/2. In the same bin, bs/ar < 17/16 and therefore r/s > 560/221 > 5/2. Lean proves the stated 3/2 and 5/2 bounds. Even without a parity condition, distinct active divisors are too widely spaced to share both a bin and a cofactor. A complete packet of 16 lifts cannot supply the desired cancellation. Every mixed term in one bin comes from separated cofactors. Because μ(ar)μ(bs) = −μ(r)μ(s), it is agreement of those residual signs on overlapping pulses that helps.

At each cut let x,y count the positive and negative unit contributions and h = |x−y|. Then

    3D − E = 6 Σ min(x,y) + Σ h(3−h).

Only h ≥ 4 costs budget. The smaller counts are cut statistics, never extra endpoint credits. The script repeats the original disjoint sorted matching in overlap_check.py and verifies D − 2Σ min(x,y) = L. The matching uses one list entry per actual endpoint. Pair products and cut statistics do not allocate endpoints.

At n = 12,397 one bin has positive mixed product, eleven have negative product and the total C is −90,674. The margin is 6 × 21,471 + 110 − 104,574 = 24,362. At n = 2,000,000 the margin is 276,614,198. All eleven selected cutoffs pass. The measurements are numerical checks. A uniform estimate for the aggregate deficit from distinct rough cofactors is still missing.

### Mixed25 recovers the row margin and loses the signed total

[Lean](MixedProbe.lean) · [Nucleus replay](MixedProbe.log) · [Reproduction](mixed_check.py) · [Rows](mixed.csv)

For a packet word in clock order count absolute values in (16,32] by A, in (32,64] by B and above 32 by M. These are local threshold counts. The positive forward reading F adds 2A + 8B + 5 at each high event using earlier counts. R uses the reversed list. The signed middle term uses the negative of this convention.

The Mixed25 identity gives F + R = 2AM + 10M + 8(M−1)B. Put D = F(word followed by 65) − F(word). The extra event is virtual and consumes no arithmetic endpoint. Then 8B = M(D+5) − F − R and 2A = D − 8B − 5. This gives the exact margin A² − 4B² even for M = 0. Before probing, rows 165329 and 166255 give (2,18,10) with opposite margins. D separates them as 9 and 13.

At x = 27916488675 and H = floor(sqrt(3x)) = 289395, the reproduction enumerates squarefree d coprime to six in (H/2,H] with nonempty clocks exactly 3 through 6. At clock k sum the restricted Möbius weights over max(d, floor(H/d), k, floor(6x/(d(k+1)))) < e ≤ min(H, floor(6x/(dk))). Multiply by μ(d) for signed packets. Zero padding does not affect the readings. The CSV contains the 117 matches to the initial triple plus two further rows. It records raw differences before the row sign.

| d | μ(d) | raw differences | classes | M,F,R,D | signed sum |
|---|---|---|---|---|---|
|156593|−1|16,9,−54,78|0023|2,18,10,13|−49|
|166255|−1|64,−68,−14,12|2300|2,18,10,13|6|
|165413|1|40,−30,−72,63|2132|3,35,33,23|1|
|165419|1|41,−32,−69,59|2132|3,35,33,23|−1|

The last two rows agree even on their entire class word and row weight. Each row is evaluated separately. Half-open intervals partition its eligible pairs without reusing (d,e), with d < e. Distinct rows may share e. No disjoint matching of individual vertices is asserted. Python checks the arithmetic origin. Lean checks the list calculations and general identities.

For n disjoint blocks of two fresh packets, (65,65) and (65,−65) both yield (2n,10n,10n,5), with totals 130n and zero. This excludes a square-root bound from these readings and disjointness alone for arbitrary signed lifts. It does not show that the coherent family occurs in divisor arithmetic.

A separate signed measurement gives (S+t)² − (S−t)² = 4tS. The CSV evaluates both energies at t = 1 on the same stored sum. They are two evaluations of one datum and carry no extra matching credit. Opposite unit totals give energies (4,0) and (0,4). A uniform estimate still requires arithmetic control of the signed contributions across distinct owners. No principal-window estimate, RH or GRH enters these results. Independent cancellation remains open.

### Two-polarity Vernier across rows

[Lean](PolarRows.lean) · [Nucleus replay](PolarRows.log) · [Reproduction](polar_check.py) · [Exact cases](polar.csv)

At x = n² put H = floor(√3 n). Take the r active sites n < d ≤ H with signs s(d) = μ(d) restricted to units modulo six. Let T be their sum. Put I(d,e) = 1 when 3x < 2de ≤ 4x and zero otherwise. Let k count active sites with I(d,d) = 1.

Store b(d) = s(d) Σ_{e>d} s(e) I(d,e), and define z(d) = s(d) Σ_{e>d} s(e) + b(d). Each off-diagonal pair has a unique smaller owner. The two probes evaluate the same stored row at references +1 and −1. No new vertex enters the sum.

    E± = Σ (z(d) ± 1)²
    E+ − E− = 4 Σ z(d) = 2(T² − r + 2 Σ b(d))
    W = r + k + (E+ − E−)/2 = T² + k + 2 Σ b(d)

The unweighted triangle alone gives (T² − r)/2, on any interval. An O(n) aggregate there already requires T = O(√n) for r = O(n). The full square-cutoff question allows global compensation. Its exact budget |W| ≤ Cn places the energy difference within 2Cn of −2(r+k). This equivalence supplies no independent inequality. The candidate GLn analogy motivates retaining a main term. No external theorem, principal-window estimate, RH or GRH is used.

**Disjoint row owners.** Scan in order. Push each site unless it opposes the top sign, in which case pop and pair the two positions. The intervening sites were already paired, so their mass vanishes. The original plain charges of this pair add to −1 exactly. Strip charges stay attached to the original owners. Every surviving position has the same sign. Write P and N for positive and absolute negative totals of paired strip charges, and U for the signed strip total on survivors. Then

    W = T² + k + 2(P − N + U).

The Lean deletion relation proves the owner, diagonal and charge identities for every such deletion trace, including deletions with unbalanced interiors when plain charges are recomputed. The local −1 assertion for original rows requires balanced interiors. Disjointness applies to row positions in the matching. Individual e may occur in different products. This is no certificate of a vertex-disjoint matching of all products.

**Arithmetic checks.** Python checked 516 cutoffs, with a direct double sum through n = 512. At n = 900 both energies equal 18137 and W = 254, entirely diagonal. At n = 1000000 there are 111230 disjoint pairs and 58 single owners. P = 101375, N = 189373, U = 0 and W = −115046. Lean checks the general list algebra. Python supplies arithmetic instantiation and the stack traces. Arbitrary coherent signs give a quadratic target even without the strip. This does not refute cancellation for actual Möbius weights. The unresolved task is to control the signed strip jointly with the survivor square across all cutoffs.

### Global product-strip test and fixed-product reinforcement

[Lean](StripTest.lean) · [Nucleus replay](StripTest.log) · [Reproduction](strip_check.py) · [Exact controls](strip.csv)

For x = n² take the squarefree sites U coprime to six in (n, floor(√3 n)]. Put T = Σ μ(d) on U. Let r(k) count ordered factorizations de = k in U × U. Grouping the global form gives

    W = T² + Σ_{3n² < 2k ≤ 4n²} λ(k) r(k).

Here λ(k) = (−1)^Ω(k) counts prime factors with multiplicity in the exponent. On squarefree inputs λ equals μ. Complete multiplicativity therefore fixes every sign at a given product, including shared-prime cases. The diagonal remains present. Distinct unordered pairs with the same product are vertex-disjoint because a positive factor determines its partner. A diagonal contributes once and each strict pair has algebraic weight two. Across products a site can recur, so summing these matchings as independent endpoint capacity would be invalid.

At n = 1000 the product 1616615 has the four strict pairs (1001,1615), (1045,1547), (1105,1463), (1235,1309). All eight endpoints are eligible and distinct. The strip contribution is +8. Compensation among strict pairs requires different products.

**A test that keeps total sign balance.** Set n = 20t. Take three disjoint intervals (21t,22t], (25t,26t], (33t,34t]. For any selected sites there, with signed block sums L, M, H, the global kernel 1 + [3n² < 2de ≤ 4n²] gives

    (L+M+H)² + M² + 2LH.

Take 4a sites per interval. Put respectively (3a,0,3a) or (4a,2a,0) positive signs in them and make the others negative. Both selections have 6a disjoint opposite-sign pairs. The two forms are 24a² and −32a². These are reassigned signs. They are controls for a proof relying on the kernel, support and matching alone.

**Extension to every site, by hand.** Give all remaining sites alternating signs in increasing order. Their total and every interval sum have magnitude at most one. Each strip row meets the remaining sites in an interval in that order. With r sites overall and b selected, the remaining square and strip terms cost at most 1 + (r−b) + 2b ≤ 2n, since r < n. The total imbalance is at most one. In each length-t block at least t/3 − 2 integers are coprime to six. Exclude multiples of j² for 5 ≤ j ≤ √(34t). The exclusions are at most t/4 + √(34t), by summing 1/j² ≤ 1/(j−1) − 1/j. Thus a can grow linearly in t on the actual support. The two reassigned responses grow quadratically in opposite directions.

**Scope.** Lean checks the product regrouping, partner uniqueness, interval classification, block compression, signed forms and stability under the stated linear error. The density and alternating-complement arguments above are hand deductions. Python checks 107 cutoffs with interval sums and independently groups products for the first 100. At n = 184020 all three assignments on 40950 sites admit 20475 disjoint opposite-sign pairs, with zero total. Actual W = −12778 versus +11693050 and −15595998 in the controls. This matching certifies owner balance only. It does not realize the full quadratic form as a vertex-disjoint sum.

The missing arithmetic estimate is joint compensation of T² and the restricted Liouville sum at O(n). Estimating each separately is stronger. No principal-window estimate, RH or GRH enters the argument. The uniform bound for genuine Möbius signs remains open.

### Transferring a prime estimate to the signed strip

[Lean](PrimeTransfer.lean) · [Nucleus replay](PrimeTransfer.log) · [Reproduction](prime_check.py) · [Exact cases](prime.csv)

For the preceding global strip form write K(d,e) = 1 + [3n² < 2de ≤ 4n²]. For each active row d choose its least prime factor p and write d = pu. Let P(u) be the resulting set of primes for each cofactor. Since all sites are squarefree and coprime to six,

    W = −Σ_u μ(u) Σ_e μ(e) Σ_{p in P(u)} K(pu,e).

Each row has one owner. Individual e can recur in the double sum. This index change creates no new matching capacity. Both coefficient signs occur, so a generic one-sided upper estimate for the inner prime sum alone does not control the outer signed sum.

**A loss that survives exact prime summation.** Let n = 100t. Select squarefree u in (25t,26t] coprime to 30 and active e in (125t,130t]. Then 5u is active, 5 is its least prime and 7u exceeds the band. Thus P(u) = {5}. Every selected product lies in the strip. For the strip indicator alone the signed rectangle is −(Σ μ(u))(Σ μ(e)). Its termwise absolute cost after the prime summation equals the product of the two set sizes. The full kernel doubles both numbers.

The cost is quadratic by a hand count. In an interval of length b below 130t there are at least 8b/30 − 8 integers coprime to 30. Removing multiples of j² for 7 ≤ j ≤ √(130t) costs at most b/6 + √(130t) by telescoping 1/(j(j−1)). Both intervals therefore have linearly many eligible sites. At n = 200000 the indicator gives 832 versus 1539252 in absolute values. The full W is −4276. Python checked the exact regrouping at 55 cutoffs. This obstruction concerns applying absolute values separately for each (u,e). It leaves joint estimates open.

**Which lattice information survives?** In the low and high intervals of the preceding three-box test the two-site matrix is [[1,2],[2,1]]. Its value at (1,−1) is −2. A single positive Gram representation on the same coordinates is impossible. Also, for any diagonal sign matrix S, x ↦ Sx permutes the integer lattice. K and SKS have identical sets of values on the whole lattice. The arithmetic quantity is the value at a distinguished vector. A comparison using only invariants unchanged by that sign switch cannot distinguish the balanced controls.

**Conditional comparison.** For positive r with r ≤ D ≤ 2r, A+L ≥ 0 and nonnegative L,I, assume

    D(A−3L) ≤ r(A−mR+L) + 2DI.

Subtracting on that same family gives mR ≤ 8L+4I. A second comparison with −R gives m|R| ≤ 8L+4I for m ≥ 0. This abstracts the scalar comparison in Liu, Proposition 5.3, and Sernau's MainInequality.lean. It supplies neither the input inequalities nor an identification of their prime remainder with W. For R = W/n², m ≥ n and bounded normalized losses this would suffice. The missing input is an arithmetic construction retaining the distinguished vector, controlling both signs and accounting for all costs without repeated endpoint credit.

Lean verifies the rectangle inequalities, Möbius identities, Gram test, integer range and conditional comparison. The density count and least-prime regrouping are hand arguments. No external RH claim, principal-window bound, RH or GRH is used. The independent uniform bound remains open.

### Sign-sensitive lattice amplification audit

[Lean](MarkedLift.lean) · [Nucleus replay](MarkedLift.log) · [Reproduction](lift_check.py) · [Exact cases](lift.csv)

At the square cutoff write d for the number of active sites, s for their column of unit Möbius signs, K for the preceding symmetric kernel with entries 1 and 2, and W = sᵀKs. The intended normalized error is W/n². The Liu–Sernau scalar comparison would need a gain of order n with bounded normalized losses. This audit tests one proposed realization. It makes no claim about the validity of an external proof.

**Exact constraints.** In the band alone no site and prime multiple coexist. On its full divisor closure the relations y(pu) = −y(u) fix y(u) = μ(u)y(1) by induction on the number of prime factors. This gives a single free direction. Both global orientations give the same quadratic value.

**Relaxation.** For integer q ≥ 2 take Λ = ℤs + qℤᵈ. Choose a pivot 0 and columns s and cⱼs + q eⱼ for j ≠ 0, where cⱼ = ±1. Subtracting the marked copies gives the triangular basis. It generates Λ because s₀ is a unit and q e₀ is recovered from qs and the other q eⱼ. The index is q^(d−1). For any vector in the lattice with nonzero marked residue modulo q, every coordinate is nonzero. Thus at most one such vector can have its own disjoint set of active sites. Independence of columns cannot be spent as independence of endpoints.

**Relax the ownership requirement to test the best case.** For the metric aI−bK with b ≥ 0, positivity on the ones vector forces a ≥ bd. Hence the normalized linear coefficient of W relative to ad is at most 1/d² when ad > 0. Relative to W/n² the coefficient is at most (n/d)², bounded at positive density. This addresses the linear term in this metric, without a claim about arbitrary nonlinear heights.

For each σ = ±1 take H = 4dI−σK. It is positive definite since |xᵀKx| ≤ 2d‖x‖². Let G = (det(H) q^(2(d−1)))^(1/d). The ordinary coordinate Hadamard bound gives G ≤ (4d+2)q². In the lifted basis the exact squared column norms are Bⱼ−σW, where

    B₀ = 4d²
    Bⱼ = 4d² + q² Hⱼⱼ + 2q cⱼ (Hs)ⱼ   for j ≠ 0.

Choose the shorter orientation in every column. Since |(Hs)ⱼ| ≤ 6d, the nonpivot Bⱼ are at least 4d² + (4d−2)q² − 12dq. If 8q ≤ d and 4q² ≤ d, even the smallest Bⱼ satisfies Bⱼ−G ≥ 2d², including the pivot. Thus the comparison

    G^d ≤ ∏ⱼ (Bⱼ−w)

accepts every candidate w = σW with |w| ≤ 2d², the entire trivial range, holding the other terms fixed. It imposes no further restriction by itself. This does not establish impossibility for other metrics, additional arithmetic restrictions on the Bⱼ or different lifts.

**Audit boundary.** Lean checks the basis determinant, support obstruction, scalar positivity and multiplier bounds, conditional dimension accounting and the scalar product inequality under the displayed bounds. The divisor induction, identification of the lattice, metric expansion and application of Hadamard above are hand deductions. Python checks 13 cutoffs in both directions with q = floor(√d/2), including direct integer determinants and column evaluations at the five smallest cutoffs. At n = 184020, d = 40950, q = 101 and W = −12778. The certified lower bound on min Bⱼ − G in both directions is 5036665798, above the trivial budget 3353805000. The full-rank experiment reuses sites and earns no disjoint matching credit.

No principal-window estimate, RH or GRH is used. A successful transfer would need a separate arithmetic mechanism that puts the multiplicity into the gain per independent direction without copying signed owners. Uniform square-root cancellation remains open.

### Atom levels, Fourier periods and the cost of norm gain

[Lean](NormGain.lean) · [Nucleus replay](NormGain.log) · [Reproduction](norm_check.py) · [Exact cases](norm.csv)

**Constructing an atom from a complete Fourier grid.** Start with the N labelled modes exp(2πiks/N) sampled at integer s. Mode k has least period d = N/gcd(k,N). Every d dividing N occurs. The modes of period dividing d are the subgroup of multiples of N/d. Inclusion of these subgroups gives divisibility, and each cover multiplies by a single prime. Counting covers along a saturated chain from 1 to d gives Ω(d). This reconstructs the abstract divisor graph given the full grid and N. It does not infer missing modes from a scalar observation or select the viewer's planar embedding.

The sum of modes of period dividing d at s = 1 is zero for d > 1 by the geometric series, and one for d = 1. Subtracting all proper divisor contributions therefore gives the primitive period sum c_d(1) = μ(d). Keep the period addresses before taking this trace. At N = 900 the graph has 27 vertices, 54 covers and levels 1,3,6,7,6,3,1. Only eight primitive sums survive. At level three d = 30 gives −1 and the other six give zero. At N = 30030 the 64 vertices have 192 covers and levels 1,6,15,20,15,6,1. All survive. Python reconstructs both graphs from mode indices and checks the trace recurrence. The exact period d here differs from the local exponent clock a+1 of a viewer seat.

**Signed strip.** Take the D squarefree integers coprime to six in (n,√3 n]. Put K(d,e) = 1 + [3n² < 2de ≤ 4n²]. Let F(z) = Σ K(d,e) z^(Ω(d)+Ω(e)) on ordered pairs. Then W = F(−1). Equivalently, push the kernel mass onto the symmetric difference of prime supports. Its unnormalized Walsh coefficient at the all-ones character is W. Lean checks the parity and coefficient identities under the support assumption. Every same-level term is positive. Opposite parity must compensate both the same-level and distinct equal-parity contributions. At n = 184020 there are five levels, same-level mass 829272390, total even mass 1211786582 and odd mass 1211799360. Thus W = −12778. Two independent groupings agree at ten cutoffs. This counts each ordered term once. Repeated sites in a quadratic sum confer no matching credits.

**External source trace.** In the pinned source [normalizedPoincare](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L185) scales a translated projected Poincaré map by the rational invGainFactor. It is a different construction from the level polynomial. Write G for the log-weighted sum of [local gains](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L83). With P the selected finite sum, Q the auxiliary finite sum, J the jet sum and C the selected main term, [the accounting](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L145) gives

    2G = mP + mkQ,  R = P − C,  A = mk(J − Q),
    A − mR + 2G = mC + mkJ.

The [local divisibility theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L494) simultaneously controls colength and divisibility on a submodule for admissible lifts. In [ShortAndEnough](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L254) a raw log squared norm bounded by A − mR + 2G + X + 2E gains twice the log scalar, at most −2G + 2E + 2b. Thus A − mR + L suffices when L covers X + 4E + 2b. The factor m is already present before selecting a basis. [MainInequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87) uses a large independent family and a lower comparison on that family to remove the common main term. Its [prime remainder](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L177) involves two cutoffs and a modulus-one correction. Transferring this one-sided estimate to both signs of W requires additional arguments. This is a source audit. Only the scalar implications were replayed here.

**Direct strip obstruction, hand proof.** Test the integer map with matrix μ(d)K(d,e)μ(e). Choose increasing rows and decreasing columns in disjoint intervals so K is 2 strictly above the diagonal and 1 elsewhere. After undoing signs its r by r block has readings y_i = Σ x_j + Σ_{j>i} x_j. Recover x_0 = 2y_last − y_0 and x_{i+1} = y_i − y_{i+1}. Lean checks injectivity and all q^r outputs modulo every positive q including composite q. Varying only these columns gives at least q^r cosets modulo the preimage of q times the target lattice. Any sublattice imposing that divisibility has at least that index. This is an obstruction on the full direct map even allowing shared variables. The selected sites are distinct and no disjoint edge matching is inferred.

To obtain linearly many sites take B = 60000 and z_i = ceil(5n/4)+3Bi while z_i+B ≤ 27n/20. Pair (z_i,z_i+B] with (floor(2n²/z_i),floor(2n²/z_i)+B]. For sufficiently large n the second intervals lie in (1.45n,1.62n] and successive reciprocal endpoints differ by at least 6B/(1.35)². All intervals are disjoint. Pick an active row and column from each successful pair. The diagonal exceeds 2n², and later rows only increase the product. For i < j use d_i+2B ≤ z_j and z_j e_j ≤ 2n²+z_j B with z_j ≤ 2n and e_j ≥ n. The lower strip threshold always holds. Lean checks these inequalities.

Each interval has 20000 units modulo six. Removing multiples of squares j² for 5 ≤ j ≤ 2500 costs at most B/4 + 2496 by telescoping. At least 2500 remain. Each failed interval therefore consumes at least 2500 distinct larger-square hits. Across all intervals there are at most 2n/2500 hits by summing 2n/j² for j > 2500. From n/(30B) + O(1) pairs we lose at most 2n/2500². Hence r ≥ n/5000000 for sufficiently large n. The numerical construction instead picks the first eligible column strictly above each reciprocal threshold and drops duplicates. At n = 184020 it finds r = 4637 among D = 40950.

For exact valuation gain g−e at a prime, an integer image must be divisible to exponent at least max(0,ceil(g−e)). A colength budget De thus forces r(g−e) ≤ De. With positive log weights, totals G,E and r ≥ cD this forces cG ≤ (1+c)E. Lean checks the scalar loss implications. Requiring only floored exponents would allow an additional rounding loss per prime. The count and lattice interpretation are hand arguments. This rules out negligible relative loss for growing gain under this direct budget. A different lift could change the index cost. A matching lower bound on the same signed family is also missing. Uniform |W| = O(n) and endpoint-disjoint compensation remain open independently of the principal window, RH and GRH.

### Radical probes and atom reconstruction

[Viewer algorithm and proof](AtomFromFourier.md) · [Lean](RadicalProbe.lean) · [Nucleus replay](RadicalProbe.log) · [Reproduction](probe_check.py) · [Exact cases](probe.csv)

The common radical separates the seven level-three channels of 900. It gives φ(d) on squarefree conductors. Equal readings allow disjoint opposite-sign matches such as 41 and 55. A class of positive ordered terms escapes even matching by equal amplitude product. Its unsigned mass is not uniformly O(n). Cross-class compensation in the signed strip remains open. The viewer guide separates the elementary hand argument from the formal checks.

### Coprime and shared off-diagonal terms

[Argument and scope](GcdRay.md) · [Lean](GcdRay.lean) · [Nucleus replay](GcdRay.log) · [Integer reproduction](ray_check.py) · [Cases](ray.csv)

For D active sites with upper endpoint H, off-diagonal pairs with gcd greater than H/35 contribute positively and at most 40D in total. This uses one bounded charge per row. At n = 900 their contribution is 200. The remaining shared terms give 224 and the coprime terms give −424. The uniform signed comparison for smaller gcds is open.

### The first cofactor transition at 35

[Argument and limits](Level35.md) · [Lean](Level35.lean) · [Nucleus replay](Level35.log) · [Integer checks](level_check.py) · [Results](level.csv)

The first mixed Ω slice has a signed contribution of order n with positive asymptotic bias, despite some negative blocks. At 900 it contributes only +2 of the smaller shared +224. Its sites are disjoint across multipliers within the slice. Site 899 at cutoff 640 obstructs unrestricted iteration into the next slice. The uniform combined estimate remains open.

### Farey addition, nested Vernier pairs and signed crossings

[Construction and audit](VernierFarey.md) · [Lean](VernierFarey.lean) · [Nucleus replay](VernierFarey.log) · [Reproduction](vf_check.py) · [Cases](vf.csv)

Every reduced pair admits a Farey address. Fixed physical sums are matchings. Square centers are sparse, and even all dilated 6k±1 pairs cannot cover all but o(n) sites with O(n) total displacement. This hand obstruction concerns an unsigned cost. The signed crossing estimate and uniform independent cancellation remain open.

### Farey adjacency and the minimum signed crossing peak

[Proof and scope](FareyCuts.md) · [Lean](FareyCuts.lean) · [Nucleus replay](FareyCuts.log) · [Reproduction](cut_check.py) · [Cases](cuts.csv)

Mediant addresses cannot be adjacent to one another. Parent edges can give complete matching at a fixed order. An exact prefix criterion optimizes the peak for maximum pairings. On all twelve tested bands coprime swaps realize the same optimum. At n = 184020 even a perfect matching leaves the full signed sum in the crossing term. Balanced substitute signs on the same sites show why geometry alone is insufficient. The Möbius estimate stays open.

### Moving reciprocal boundaries and the 3/4 Farey matching

[Proof and limits](Boundary34.md) · [Lean](Boundary34.lean) · [Nucleus replay](Boundary34.log) · [Reproduction](bdy_check.py) · [Exact cases](bdy.csv)

The determinant condition |4a−3b| = 1 pairs distinct sites without reuse. Aligning the two cuts costs at most one per pair. The interval [1.31n,1.32n] evades every sublinear raw-cut alignment strategy of this type. Its internal contribution is twice a signed square. Compensation with the remaining terms stays open.

### A second exchange and the surviving signed form

[Proof and source audit](SecondSwap.md) · [Lean](SecondSwap.lean) · [Nucleus replay](SecondSwap.log) · [Reproduction](swap_check.py) · [Cases](swap.csv)

Consecutive exchanges on three ordered lists bound the two second-odd contributions together in absolute value by 6D. Even after removing the mean, the joint even space supports large readings of either sign for general test vectors. The uniform Möbius estimate remains open.

### Successive averaging and first retirement

[Analysis](PairCascade.md) · [Lean](PairCascade.lean) · [Nucleus replay](PairCascade.log) · [Reproduction](cascade_check.py) · [Cases](cascade.csv)

Every original ordered product is charged at its first retirement. A level with N live blocks of size b costs at most 24b²N. A fourfold drop in block count can still accumulate logarithmically. The estimate for actual Möbius signs remains open.

### Vernier interference between retirement depths

[Analysis](DepthVernier.md) · [Lean](DepthVernier.lean) · [Nucleus replay](DepthVernier.log) · [Reproduction](depth_check.py) · [Cases](depth.csv)

The remote cells have total absolute contribution at most 24G/2^L for a depth gap greater than L. Choosing 2^L D at least G leaves an adaptive band containing the open signed estimate. The band width is not known to be bounded.

### Connecting Vernier x-axis cancellation to the depth response

[Bridge and phase test](AxisDepth.md) · [Lean](AxisDepth.lean) · [Nucleus replay](AxisDepth.log) · [Reproduction](axis_check.py) · [Cases](axis.csv)

The original FourierHelix and ThreeToothVernierBridge modules feed a common measurement. It gives exactly four times W at zero phase. The new third-turn filter isolates the lags divisible by three. Uniform cancellation remains open.

### Alpöge parity averaging and the Helix bridge

[Transfer audit](GaussShift.md) · [Lean](GaussShift.lean) · [Nucleus replay](GaussShift.log) · [Reproduction](gauss_check.py) · [Cases](gauss.csv)

The even character average gives the diagonal. Each signed ratio class contributes at most 2D in magnitude. The nonprincipal even sum cannot vanish for the chosen moduli. Its discrepancy from the diagonal main term remains open at linear scale.

### Ramanujan conductor fold

[Analysis](ConductorFold.md) · [Lean](ConductorFold.lean) · [Nucleus replay](ConductorFold.log) · [Reproduction](fold_check.py) · [Cases](fold.csv)

Each off-diagonal response sums to −1 over the complementary shells. The late reflections form a matching with linear cost after summation. The earlier signed sum remains open.

### Transverse Vernier symmetry

[Analysis](Transverse.md) · [Lean](Transverse.lean) · [Nucleus replay](Transverse.log) · [Reproduction](trans_check.py) · [Cases](trans.csv)

Mixed dyadic and triadic signs give one partner at a fixed large product. Different scales collide at 919. The global early estimate remains open.

### Small-product Ramanujan interference

[Analysis](SmallGrid.md) · [Lean](SmallGrid.lean) · [Nucleus replay](SmallGrid.log) · [Reproduction](grid_check.py) · [Cases](grid.csv)

On each complete active rectangle the full response vanishes and the complementary coefficient is −1. The signed estimate remains open.

### Joint odd characters and two positive tests

[Analysis](OddJoint.md) · [Lean](OddJoint.lean) · [Nucleus replay](OddJoint.log) · [Reproduction](odd_check.py) · [Cases](odd.csv)

The two local odd projectors restore relative residue orientation. Two nonnegative energies share a main term. A uniform bound on their excess remains open.

### Exact Möbius compensation on four crossing rectangles

[Analysis](CrossSquare.md) · [Lean](CrossSquare.lean) · [Nucleus replay](CrossSquare.log) · [Reproduction](cross_check.py) · [Cases](cross.csv)

Eight disjoint multiplier ranges produce opposite arithmetic squares. The equal-cofactor slice is a matching. A separate finite Fourier reduction retains the complex square and the main term. The full estimate remains open.

### Signed phase boundary

[Analysis](EdgeFilter.md) · [Lean](EdgeFilter.lean) · [Nucleus replay](EdgeFilter.log) · [Reproduction](edge_check.py) · [Cases](edge.csv)

Disjoint opposite pairs with signed prefix height h change the full grid form by at most 4hD. Clipping minimizes the number of remaining sites at that height. The uniform signed residual estimate stays open.

### Growing height with synchronized cuts

[Analysis](TwinRise.md) · [Lean](TwinRise.lean) · [Nucleus replay](TwinRise.log) · [Reproduction](twin_check.py) · [Cases](twin.csv)

On the sharp product strip, synchronized lower and upper steps have boundary energy at most D even with unbounded height. Lower steps alone can cost at least c n h² at the same height. The signed remainder estimate stays open.

### Successive synchronized bands

[Report](WindowGate.md) · [Lean](WindowGate.lean) · [Nucleus replay](WindowGate.log) · [Cases](gate.csv) · [Reproduction](gate_check.py) · [Independent test](gate_direct.py)

Only a narrow row interval sees deletions. Total slot and row incidences bound the change in W. Disjoint endpoints can still yield cubic boundary energy. The uniform signed residual estimate is open.

### Complementary ratios and five-layer allocation

[Report](RatioCycle.md) · [Lean](RatioCycle.lean) · [Nucleus replay](RatioCycle.log) · [Cases](ratio.csv) · [Reproduction](ratio_check.py)

Two substrip ratios permit disjoint allocation throughout the band. The hand proof uses short interval estimates to reach any fixed coverage tolerance. Every fixed width leaves linearly many isolated sites. Uniform signed cancellation remains open.

### Isolated sites across successive widths

[Analysis](FirstContact.md) · [Lean](FirstContact.lean) · [Nucleus replay](FirstContact.log) · [Cases](contact.csv) · [Reproduction](contact_check.py)

One sweep with frozen nearest distances has linear boundary energy and linear cost across all widths. Recomputing distances incurs a new budget. The terminal signed estimate is open.

### Inherited gaps across refreshes

[Report](GapRefresh.md) · [Lean](GapRefresh.lean) · [Nucleus replay](GapRefresh.log) · [Cases](gap.csv) · [Reproduction](gap_check.py)

Each width has a linear budget across all refreshes. A selected-subset construction rules out a geometry-only linear bound on total span or signed change. The full band and the actual ratio survivors remain open.

### Global signed autocorrelation

[Report](GlobalSlope.md) · [Lean](GlobalSlope.lean) · [Nucleus replay](GlobalSlope.log) · [Cases](slope.csv) · [Reproduction](slope_check.py) · [Sage](slope_sage.py)

Finite secants, signed area and the trace obstruction for common positive envelopes. The uniform arithmetic estimate remains open.

### Shared diversity and equal-span alternatives

[Report](SharedPrice.md) · [Lean](SharedPrice.lean) · [Nucleus replay](SharedPrice.log) · [Cases](price.csv) · [Reproduction](price_check.py)

A sharp triangle cost and an obstruction for arbitrary disjoint opposite-pair removals from the full Möbius population. The prescribed sweep and the undeleted form remain open.

### Oriented pairs and the exact six-sector clock

[Construction and proof](OrientedClock.md) · [Lean](OrientedClock.lean) · [Nucleus replay](OrientedClock.log) · [Cases](clock.csv) · [Reproduction](clock_check.py)

Directed displacements leave an obstruction under arbitrary moves. The ranked clock preserves both product cuts. High modes have a linear bound. The signed low-frequency estimate remains open.

### Successive signed clock conductors

[Proof and worked example](SuccessiveClock.md) · [Lean](SuccessiveClock.lean) · [Kernel replay](SuccessiveClock.log) · [Exact table](successive.csv) · [Reproduction](successive_check.py)

The half-turn differences can reinforce or oppose each other. An aggregate gain test retains the signs and the total square. Its uniform arithmetic bound is open.

### Balanced rank blocks on a six-sector clock

[Argument and example](GainBand.md) · [Lean](GainBand.lean) · [Kernel replay](GainBand.log) · [Exact calculations](gainband.csv) · [Reproduction](gainband_check.py)

An order-preserving choice of ticks controls a growing band simultaneously for the full and refreshed populations. The complement with the total square remains open.

### Higher conductors and prime cofactor descent

[Report](PrimeDescent.md) · [Lean](PrimeDescent.lean) · [Nucleus replay](PrimeDescent.log) · [Cases](descent67.csv) · [Reproduction](descent67_check.py)

Higher conductors reinforce the square at 900 and overshoot it at 200000. Large common primes give disjoint smaller forms with contracting normalized weights. The signed remainder estimate remains open.

### A conductor cutoff for each prime block

[Report](OccupancyBand.md) · [Lean](OccupancyBand.lean) · [Nucleus replay](OccupancyBand.log) · [Cases](occupancy68.csv) · [Reproduction](occupancy68_check.py)

For disjoint blocks with s active sites each, the nonconstant periods through N/s cost at most one unit per site on the original clock. The total square, later periods and outside interactions remain open together.

### All conductors on the large-prime tail

[Report](PrimeTail.md) · [Lean](PrimeTail.lean) · [Nucleus replay](PrimeTail.log) · [Cases](tail69.csv) · [Reproduction](tail69_check.py)

For sufficiently large n the common primes from n divided by floor(log₂ n) up to n have linear aggregate cost including the constant and every conductor. Smaller blocks of primes have a tapered period allowance. The global estimate remains open.

### Signed strips and the number of linear measurements

[Report](ProbeRank.md) · [Lean](ProbeRank.lean) · [Nucleus replay](ProbeRank.log) · [Cases](rank70.csv) · [Reproduction](rank70_check.py)

For unrestricted real signals on the full arithmetic support, removing sublinearly many linear measurements leaves unbounded strip Rayleigh quotients of both signs. Fixed-width bin sums give a matching linear-order upper construction. Actual Möbius cancellation remains open.

### Adaptive compression of the signed strip

[Report](SparseStrip.md) · [Lean](SparseStrip.lean) · [Nucleus replay](SparseStrip.log) · [Cases](sparse71.csv) · [Reproduction](sparse71_check.py)

An adaptive construction keeps at most two weighted sites per cell and preserves the total signed mass exactly. With square-root cell width the form changes by at most 12n over the entire sweep. Cancellation on the weighted representatives remains open.

### Exact bilinear compression of every active conductor

[Report](FoldLedger.md) · [Lean](FoldLedger.lean) · [Nucleus replay](FoldLedger.log) · [Cases](fold72.csv) · [Reproduction](fold72_check.py)

Two integer weighted lists reproduce every signed conductor total on the original clock. For polynomial clock size each needs only O(log² n) distinct sites. The mixed signed estimate remains open.

### Disjoint rounds and successive conductors

[Report](MatchingArc.md) · [Lean](MatchingArc.lean) · [Nucleus replay](MatchingArc.log) · [Cases](arc73.csv) · [Reproduction](arc73_check.py)

A distribution of actual matchings keeps every score within twelve of the uniform matching mean. Its expected nonconstant conductor readings have total absolute error at most four in matching units. The construction uses the mean. Its independent arithmetic bound remains open.

### Local switches and the total square

[Report](LocalRound.md) · [Lean](LocalRound.lean) · [Nucleus replay](LocalRound.log) · [Cases](local74.csv) · [Reproduction](local74_check.py)

A tournament of disjoint rounds uses relative score changes and rounded errors. Its final matching is within five of the mean. The higher bands can increase or decrease the constant term. The uniform arithmetic estimate remains open.

### Physical log phases and twisted doubling

[Report](PhysicalFold.md) · [Lean](PhysicalFold.lean) · [Nucleus replay](PhysicalFold.log) · [Cases](phase75.csv) · [Reproduction](phase75_check.py)

Each leading conductor has an exact product test on a sufficiently refined clock. The highest conductor agrees across order-preserving clocks. The next one can change. The constant and the leading signed tests still need a joint bound.

### One dyadic grid and disjoint boundary corrections

[Report](BoundaryPath.md) · [Lean](BoundaryPath.lean) · [Nucleus replay](BoundaryPath.log) · [Cases](path76.csv) · [Reproduction](path76_check.py)

Averaging every digit on one common grid leaves a single joint error. Aligning one boundary puts that error on disjoint pairs and singletons. The signed interior estimate remains open.

### Six boundary cells and surviving partner signs

[Report](WideCollar.md) · [Lean](WideCollar.lean) · [Nucleus replay](WideCollar.log) · [Cases](wide77.csv) · [Reproduction](wide77_check.py)

Enlarging the two boundary cells destroys the matching property. The widened region still costs at most three times the occupied population. The constant and interior remain open.

### The removed square over every refresh

[Report](RemovedBand.md) · [Lean](RemovedBand.lean) · [Nucleus replay](RemovedBand.log) · [Cases](drop78.csv) · [Reproduction](drop78_check.py)

The removed square costs at most 96n on every translated strip and 192n on any consecutive conductor band. This includes interactions across different widths. The combination of the full form and mixed term remains open.

### Short intervals and adaptive mixed terms

[Report](MixedShift.md) · [Lean](MixedShift.lean) · [Nucleus replay](MixedShift.log) · [Cases](shift79.csv) · [Reproduction](shift79_check.py)

For the full Möbius input the hand proof uses Matomäki–Radziwiłł to save a power of the logarithm in the cost of changing to refreshed survivors. Lean verifies finite estimates. The linear bound and the full form remain open.

### Ranked short intervals

[Report](RankTail.md) · [Lean](RankTail.lean) · [Nucleus replay](RankTail.log) · [Cases](rank80.csv) · [Reproduction](rank80_check.py)

The hand argument bounds the refresh change by O(n (log n)^(99/100)). Lean verifies the conditional rank and summation steps. The full form and uniform linear bound remain open.

### Signed cut flow across widths

[Report](CutFlow.md) · [Lean](CutFlow.lean) · [Nucleus replay](CutFlow.log) · [Cases](cut81.csv) · [Reproduction](cut81_check.py)

Sorted opposite endpoints realize the minimum total span D. The refresh change is bounded by 96n + 4D, uniformly over physical translations. Linear growth of D for the full input and the bound on the initial form remain open.

### Mean square over physical translations

[Report](ShiftMean.md) · [Lean](ShiftMean.lean) · [Nucleus replay](ShiftMean.log) · [Cases](mean82.csv) · [Reproduction](mean82_check.py)

For fixed disjoint refreshes, the mixed reading and its maximal dyadic fold have RMS bounded by n times any inverse power of log n by a hand argument. Shift zero and the full form remain open. Lean verifies conditional finite energy steps.

### Uniform late folds at physical shift zero

[Report](LateFold.md) · [Lean](LateFold.lean) · [Nucleus replay](LateFold.log) · [Cases](late83.csv) · [Reproduction](late83_check.py)

For fold sizes at least n exp(−c (log n / log log n)^(1/3)), a hand argument controls every consecutive centered survivor band by O(n) at every translation. This saves a growing number of depths. The constant and earlier digits remain open.

### A sharp cutoff for all physical folds

[Report](SharpPhase.md) · [Lean](SharpPhase.lean) · [Nucleus replay](SharpPhase.log) · [Cases](sharp84.csv) · [Reproduction](sharp84_check.py)

A hand estimate truncates to frequencies through n with error at most 3D per normalized fold, where D counts active sites. A consecutive band costs at most 6D in truncation error. The residual target is a signed sum of complex squares together with the constant.

### Low-frequency stability under disjoint refreshes

[Report](LowRefresh.md) · [Lean](LowRefresh.lean) · [Nucleus replay](LowRefresh.log) · [Cases](low85.csv) · [Reproduction](low85_check.py)

Below n^(2/3−ε), the absolute weighted change in the complex squares saves every fixed power of log n against n by a hand argument. The signed value before removal still needs an independent estimate.

### Zero density and refresh stability

[Hand argument](DensityBand.md) · [Lean](DensityBand.lean) · [Nucleus replay](DensityBand.log) · [Cases](density86.csv) · [Reproduction](density86_check.py)

The proposed Mellin argument extends stability of the weighted change to each fixed exponent below 13/15. Lean verifies the finite budget steps under their hypotheses. Uniform cancellation of the original signed modes and constant remains open.

### A crossing test for the conductor estimates

[Report](CrossProbe.md) · [Lean](CrossProbe.lean) · [Nucleus replay](CrossProbe.log) · [Cases](probe87.csv) · [Reproduction](probe87_check.py)

Balanced changes preserve the initial residue totals but can force a large refreshed reading on the full support. The genuine Möbius question remains open. Lean verifies the algebra. The analytic transfer and the control construction are hand arguments.

### Multiplicative twists at the upper crossing

[Report](PrimeTwist.md) · [Lean](PrimeTwist.lean) · [Nucleus replay](PrimeTwist.log) · [Cases](twist88.csv) · [Reproduction](twist88_check.py)

The prime and five-times-prime sites expose compensation in a genuine tile. Multiplicative controls can still have large refreshed sums when prime signs can change with the cutoff. The genuine global bound remains open.

### Mean of the upper crossing, conditional on a short-interval estimate

[Proof and input](TileMean.md) · [Lean](TileMean.lean) · [Nucleus replay](TileMean.log)

TileMean.fromMajorArc derives the O(n / log⁴ n) normalized mean from an explicit external Möbius progression hypothesis. The proof includes exceptional centers. The input and the global uniform estimate remain open in this formalization.

### One fixed length suffices for the major arc input

[Analytic sources](AnalyticSources.md) · [Reduction](BlockArc.md) · [Lean](BlockArc.lean) · [Replay](BlockArc.log)

BlockArc.major and BlockArc.mean are conditional on FixedMean. The analytic saving in that premise remains unproved in Lean.

### Dual Fourier test for FixedMean

[Derivation](DualBand.md) · [Lean](DualBand.lean) · [Replay](DualBand.log) · [Tests](dual91_check.py) · [Table](dual91.csv)

The rolling sign identity is exact. The transfer requires separate spectral power and approximation inputs. Finite truncation errors are large.

### Exact additive Fourier alternative

[Report](ExactDFT.md) · [Lean](ExactDFT.lean) · [Nucleus replay](ExactDFT.log) · [Test](exact92_check.py) · [Table](exact92.csv)

The exact cyclic multiplier and high-frequency estimate leave a low arc power hypothesis. The earlier logarithmic approximation question remains separate.

### Ternary carrier and dyadic refinement

[Report](TernaryArc.md) · [Lean](TernaryArc.lean) · [Replay](TernaryArc.log) · [Test](tern93_check.py) · [Table](tern93.csv)

The combined cost is exactly three times the separate low-frequency power. The analytic bound remains open.

### From short windows to arc power

[Report and external argument](ShortArc.md) · [Lean](ShortArc.lean) · [Replay](ShortArc.log) · [Test](short94_check.py) · [Table](short94.csv)

The all-depth bound follows from a short moment estimate. The analytic theorem is external. The uniform signed bound remains open.

### Unit cells for both residue classes

[Report](CellArc.md) · [Lean](CellArc.lean) · [Replay](CellArc.log) · [Check](cell95_check.py) · [Table](cell95.csv)

RealStarts implies ShortMoment with one exceptional set shared by both channels. The short-interval theorem remains external.

### Fixed-residue short intervals and three scales

[Comparison](CompareArc.md) · [Lean](CompareArc.lean) · [Replay](CompareArc.log) · [Three scales](ScaleArc.lean) · [Scale replay](ScaleArc.log) · [Hand proof](RealStartsAudit.md) · [Companion proofs](CompanionProofs.md)

The constant-factor Type I estimate is unconditional. The full comparison and the pointwise bound remain open in Lean.

### Type II product fidelity

[Report](TypeTwo.md) · [Lean](TypeTwo.lean) · [Replay](TypeTwo.log) · [Test](type97_check.py) · [Data](type97.csv)

A truncated convolution reconstructs each Möbius coefficient above the cutoff. The analytic character bounds remain open.

### Twisted factors and the cofactor cutoff

[Lean](PartnerBand.lean) · [Replay](PartnerBand.log) · [Derivation](PartnerBand.md) · [External analytic input](PartnerSource.md)

A common dyadic residue bound V gives both twisted factors a bound of 2 L² V. The short-interval comparison and global cancellation remain open.

### The square-root boundary in Type II

[Lean](ScaleSplit.lean) · [Replay](ScaleSplit.log) · [Argument and checks](ScaleSplit.md)

The ordered pairs of the large term have a disjoint block assignment even when both factors exceed the square root. The block mean-square estimate remains open.

### Frequency comparison on all three short-interval scales

[Lean](FreqGate.lean) · [Replay](FreqGate.log) · [Argument and outstanding inputs](FreqGate.md)

Retaining TH/X in the target covers every block up to the square root at the chosen lengths. The mean-value and dyadic Möbius bounds are hypotheses.

### Product and companion mean values proved

[Lean](LogMean.lean) · [Replay](LogMean.log) · [Proof and endpoint accounting](LogMean.md)

LogMean.actual proves both mean values for the clipped factors. LogMean.dyadic retains the dyadic Möbius input. Individual divisor endpoints may recur and their multiplicity is charged.

### Weighted spectrum and moving endpoints

[Lean](TailPower.lean) · [Replay](TailPower.log) · [Derivation and hand proof](TailPower.md)

The weighted integral over all frequencies costs at most three times the dyadic budget. [Moving.movingWindow](Moving.lean) now verifies the log-coordinate transfer to additive intervals.

### Moving intervals and Plancherel

[Lean](Moving.lean) · [Replay](Moving.log) · [Argument and scope](Moving.md)

Moving.movingWindow verifies the earlier hand transfer for arbitrary finite real coefficients on positive integers. Moving.noOverspend bounds normalized site incidence. Moving.product still requires the arithmetic source and saving. The global signed estimate remains open.

### Which cutoffs can supply the moving-window saving?

[Lean](LaneScale.lean) · [Replay](LaneScale.log) · [Scope](LaneScale.md)

The singleton prime 31 rules out the stated source and saving together at cutoff 30 for N at least 31, R at least two and F at least one. The growing-cutoff transfer assumes the local twisted Möbius estimate.

### Signed interference between successive lane refinements

[Lean](LaneFold.lean) · [Replay](LaneFold.log) · [Worked pairs](LaneFold.md)

Every distinct pair in one lane separates once. Equal spacing allows either sign. The criterion for the source is exact and the uniform arithmetic estimate remains open.

### Truncating the lane splits

[Lean](LaneTail.lean) · [Replay](LaneTail.log) · [Proof and 900 example](LaneTail.md)

The unresolved energy after J splits is at most the reciprocal of the current modulus plus the reciprocal of the first possible site. LaneTail.source requires only an upper estimate on the early signed sum under the stated scale conditions.

### Reciprocal weights and early interference

[Lean](LaneAbel.lean) · [Replay](LaneAbel.log) · [Two-way comparison](LaneAbel.md)

The unresolved lane energy is nonnegative. On dyadic intervals the maximal normalized twisted prefix and maximal reciprocal lane are comparable within a factor of three. The arithmetic prefix saving is still needed.

### Two twisted prefixes for both lanes

[Lean](LanePeel.lean) · [Replay](LanePeel.log) · [Finite threshold calculation](LanePeel.md)

LanePeel.source transfers prefix estimates for the ordinary twist and the real character modulo three to both mod-six lanes. Each triadic depth carries an explicit threshold cost. The two arithmetic bounds are hypotheses.

### From integer frequencies to the real band

[Lean](LaneGrid.lean) · [Replay](LaneGrid.log) · [Proof and scope](LaneGrid.md) · [Multiprime comparison](PrimeLanes.md)

The two prefix inputs on the nonnegative integer grid through K suffice for both real-frequency lanes on the symmetric band. The loss is one plus half the natural logarithm of two. The grid estimates are still required.

### Checking prefix gaps from both ends

[Lean](LaneMesh.lean) · [Replay](LaneMesh.log) · [Scope and numerical comparison](LaneMesh.md)

A squarefree mass test fills gaps between sampled prefix endpoints. The diagnostic at 900 agrees with enumeration in floating point. The cutoff allowance is provably too large to supply the product saving there.

### Six slots and signed interference

[Lean](SixGrid.lean) · [Replay](SixGrid.log) · [Accounting and open sample bound](SixGrid.md)

A three-site Möbius witness defeats every clipped order at a local budget. Keeping negative splits repairs the witness. The uniform signed grid budget remains open.

[Analytic supplement](SixGridAnalytic.md) gives a hand argument for inverse-log budgets on polynomial frequency bands using external zero-free estimates. Formalization and unrestricted transfer remain open.

### Polynomial slot bounds to weighted product energy

[Lean](SlotPower.lean) · [Replay](SlotPower.log) · [Scale and budget](SlotPower.md)

The product cutoff fits inside U²ᵖ when H ≥ R⁹ and R²¹ ≤ X ≤ Uᵖ. The analytic fine-slot bound remains an input.

### Signed blocks across all conductor depths

[Lean](StarLane.lean) · [Replay](StarLane.log) · [External input and worked lattice](StarLane.md)

A common progression bound E controls every contiguous signed block without a depth factor. The analytic input remains external.

### From the progression estimate to a moving mean square

[Lean](AnalyticPass.lean) · [Replay](AnalyticPass.log) · [Scope and remaining input](AnalyticPass.md)

The progression estimate VK is an explicit hypothesis. It supplies the logarithmic savings for the signed path, both factors, weighted product and moving-window mean square under the stated ranges. The global pointwise bound remains open.

### Thin progressions and the absolute cost of late splits

[Lean](ThinVK.lean) · [Replay](ThinVK.log) · [Proof and limitations](ThinVK.md)

Counting removes the thin cases from VK. A separate unconditional estimate bounds the absolute costs of any finite selection of late splits. Each ordered pair separates at most once. Endpoint-disjoint matching remains open.

### Flat-sky phases and the cusp

[Lean](SkyLift.lean) · [Replay](SkyLift.log) · [Two-frequency comparison and limitations](SkyLift.md)

The disk map preserves orientation across the seam. Keeping both Möbius signs gives a fourth-order phase error on the unit circle. In the interior, radial loss must also be paid. Uniform cancellation remains open.

### Mirrored flow and endpoint separation

[Lean](SkyMirror.lean) · [Replay](SkyMirror.log) · [Mirrored products](SkyMirror.md)

A product reflection separates the two sides of one match. Two matches can still use the same site. The global bound remains open.

### Half-turn and mod-six reflection

[Lean](MirrorSix.lean) · [Replay](MirrorSix.log) · [Residue test](MirrorSix.md)

The direct half-turn mirror misses the interval. The translated mirror has a residue obstruction at every higher dyadic refinement of six. The global bound remains open.

### Farey mirrors and quaternion rotations

[Lean](SpinOrbit.lean) · [Replay](SpinOrbit.log) · [Worked triple](SpinOrbit.md)

At 1800 the rotating sum vanishes on three disjoint edges with scalar mass −6. The global bound remains open.

### Noncommuting rotations and product returns

[Lean](SpinReturn.lean) · [Replay](SpinReturn.log) · [Return theorem](SpinReturn.md)

Every word in the two tested rotors that returns a unit product to the phase plane gives an old third-turn position. The global estimate remains open.

### Six-slot bounds on the integer frequency grid

[LaneContrast](LaneContrast.lean) · [LaneContrast replay](LaneContrast.log) · [Folded](Folded.lean) · [Folded replay](Folded.log)

LaneContrast connects [six-slot energy](FockResidual.md) to the twisted Möbius lanes. Its grid transfer requires a bound for every admissible interval and both residue classes at each sampled integer frequency. Folded bounds the residual using upper bounds on signed slot norms and lower bounds on the conductor 2, 3 and 6 energies. It also proves an eight-point interpolation error bound. To use this smaller budget, apply [LaneGrid](LaneGrid.md) directly to the resulting lane inequality. Uniform control of the early split costs and residual remains open.

The replay logs record Lean 4.35.0 and leanchecker. To repeat with Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679, build LaneGrid and FockResidual with their dependencies on LEAN_PATH, then run the following in this directory with the directory itself on LEAN_PATH.

```sh
lean -o LaneContrast.olean LaneContrast.lean
leanchecker LaneContrast
lean -o Folded.olean Folded.lean
leanchecker Folded
```

### Odd products sharpen the Farey lift

[Lean](OddTurn.lean) · [Replay](OddTurn.log) · [Parity argument](OddTurn.md)

Adjacent mirrors with both denominators drawn from odd sites above n cannot connect two odd product addresses.

### Successive conductor differences

[Lean](CrossFold.lean) · [Replay](CrossFold.log) · [Signed transfer](CrossFold.md)

The complete signed scan recovers six times the product of the two lane sums. The lane squares remain open.

### Joint endpoint and product refinement

[Lean](JointFold.lean) · [Replay](JointFold.log) · [Worked lattice](JointFold.md)

The terminal squared cost is at most four times the square of the scale. The sum of positive whole-level charges remains open.

### Interval costs on the frequency grid

[IntervalBudget](IntervalBudget.lean) | [Replay](IntervalBudget.log) | [Finite scan and scope](IntervalBudget.md)

Two primes force early cost for every refinement ending at 1260. The finite subinterval scan leaves the growing-band estimate open.

### Weil crossing transfer and balanced masks

[Lean](WeilMasks.lean) · [Replay](WeilMasks.log) · [Source trace and worked examples](WeilMasks.md)

The finite two-sign crossing test has exactly the strength of a linear signed bound. Balanced masks show why any independent rank or height estimate must exploit more than zero mean.

### Farey contacts and incidence rank

[Lean](FareyRank.lean) · [Replay](FareyRank.log) · [Lift and projection](FareyRank.md)

Gcd-tagged Farey paths visit arithmetic progressions. Lifted column independence permits reuse of original sites. The uniform signed estimate remains open.

### Phase and extension on Farey paths

[Lean](ChainPhase.lean) · [Replay](ChainPhase.log) · [Second Vernier measurement](ChainPhase.md)

The adjacent signed rows distinguish isolated edges from masked extensions. The estimate across progressions remains open.

### Signed extension classes

[Lean](ChainSplit.lean) · [Replay](ChainSplit.log) · [Two families](ChainSplit.md)

Different signed totals can share both nonconstant extension readings. Fixed-step matchings provide no common budget across steps.

### Isolated clock rectangle

[Lean](IsolatedClock.lean) · [Replay](IsolatedClock.log) · [Clock example](IsolatedClock.md)

On a fully occupied strip rectangle with no extensions the combined nonconstant part equals half the constant contribution. Global compensation remains open.

### Prime shifts and the actual Möbius sum

[Lean](PrimeBridge.lean) · [Replay](PrimeBridge.log) · [Proof assembly and open estimates](PrimeBridge.md)

The reflected discrete lift lives at composite products. Prime reindexing preserves the exact mass and fixes the sign within each cofactor. Both signed main term and accumulated replacement error remain open.

### FVLT path to independent square-root cancellation

[Path and obligations](FVLTPath.md) · [Lean](RowMirror.lean) · [Replay](RowMirror.log) · [Worked examples](RowMirror.md)

Mirror winding counts recover the strip product with its gcd. Pairing shared endpoint responses gives a conditional replacement bound. The uniform arithmetic estimates remain open.

### [Signed mirror intersections](OrbitSign.md) · [Lean](OrbitSign.lean) · [Replay](OrbitSign.log)

At 216 two disjoint pairs cancel across every conductor. Their common determinant and tick sum cannot recover the opposite signs. The signed remainder remains open.

### [Three-tick Fourier minimum](TickTriple.md) · [Lean](TickTriple.lean) · [Replay](TickTriple.log)

The mean-preserving minimum is the sum of the absolute totals of the three sorted columns. At 900 an active negative real coefficient obstructs direct ordinary autocorrelation. Uniform cancellation is open.

### Divisor height and the two Fourier channels

[PhaseSix](PhaseSix.md) separates signed rotation from an antipodal shift. [Lean](PhaseSix.lean) and [kernel replay](PhaseSix.log) cover the monomial, the Div(900) projection and the finite Fourier identities. The ranked application and sign controls are hand arguments. Complete unweighted lag sums cannot force a linear bound. The actual weighted Möbius estimate remains open.

### Prime growth, Clifford exchange and weighted classes

[PrimeFold](PrimeFold.md) describes the unordered phase pair and the two strip responses. [Lean](PrimeFold.lean) and [Nucleus replay](PrimeFold.log) check the seam algebra, uniqueness on squarefree inputs, the truncated law and conditional class identities. The quotient topology and arithmetic applications are hand deductions. Uniform cancellation remains open.

### Fourier transform of the Möbius growth law

[GrowthPen](GrowthPen.md) derives the same-parent main term on the actual squarefree band. [Lean](GrowthPen.lean) and [Nucleus replay](GrowthPen.log) verify the convolution, weighted transform and finite transfers. The unconditional analytic argument is by hand. Different parents offset the leading term in each channel, with no uniform linear remainder yet established.

### Centering on an integer clock

[CenterGrid](CenterGrid.md) moves the common prime-density reference onto a ranked grid and rounds cumulative mass with linear error. [Lean](CenterGrid.lean) and [Nucleus replay](CenterGrid.log) check the finite inequalities. The reference correction and the remaining low modes still require a joint signed estimate.

### Remove the constant mode with disjoint auxiliary pairs

[ZeroPair](ZeroPair.md) gives a bounded integer zero-sum extension on squareful reference sites with linear change in the product form. [Lean](ZeroPair.lean) and [Nucleus replay](ZeroPair.log) check the scalar, crossing and bilinear lemmas. The construction is a hand transfer. Uniform cancellation for the resulting nonconstant modes remains open.

### A single primitive clock and the character of discriminant minus 24

[CharClock](CharClock.md) keeps the mass square in two translated masks on the original physical sites. [Lean](CharClock.lean) and [Nucleus replay](CharClock.log) check the finite mask, character arithmetic and conditional error bounds. A hand argument replaces the ranked clock by a sharp sum of logarithmic phases through n up to O(n). The signed character estimate stays open.

### A continuous integral for the odd character grid

[TwinSine](TwinSine.md) bounds the variation among shifted samples on the full Möbius band by n times any fixed inverse power of log n. [Lean](TwinSine.lean) and [Nucleus replay](TwinSine.log) verify the trigonometric identities, integration and conditional transfers. The analytic estimate is by hand using an external theorem. The common value remains open.

### Positivity on disjoint intervals

[LiftCost](LiftCost.md) · [Lean](LiftCost.lean) · [Nucleus replay](LiftCost.log) · [Block check](lift140.py)

A balanced contrast forces a quadratic diagonal bill even with a free constant mode. The actual signed sums allow a cheaper correlated test in examples. Uniform arithmetic control remains open.

### Prime contrast and restoration

[LogContrast](LogContrast.md) · [Lean](LogContrast.lean) · [Replay](LogContrast.log) · [Example](bias141.py)

Equal widths retain a prime-density bias. Log weighting cancels the continuous bias, with a second prefix term on restoration. The uniform bound remains open.

### Local inheritance across Ω levels

[OmegaLocal](OmegaLocal.md) · [Lean](OmegaLocal.lean) · [Scout replay](OmegaLocal.log) · [Matching checks](omegaLocal.py)

For any fixed radius, disjoint opposite pairs contribute only linear moving-boundary error. A positive density of isolated sites precludes paying for all survivors in absolute value. The signed residual estimate is open.

### Isolated sites and complementary cuts

[CutTwin](CutTwin.md) · [Lean](CutTwin.lean) · [Nucleus replay](CutTwin.log) · [Integer experiment](cut142.py)

Four distant endpoints can cancel exactly against every current row. A first removal can enable a later cancellation. The uniform multiscale estimate remains open.

### Pure complementary cascades

[CutCore](CutCore.md) · [Lean](CutCore.lean) · [Nucleus replay](CutCore.log) · [Experiment](core143.py)

Protected extremes prevent new complementary pairs after purely complementary deletions. A hand argument leaves at least 91.88% asymptotically on the full band. Paid local passes change the question. Uniform signed control remains open.

### Mixed cascades and three signed zones

[CutOrder](CutOrder.md) · [Lean](CutOrder.lean) · [Nucleus replay](CutOrder.log) · [Integer experiment](order144.py)

After moving ordinary deletions first, complementary pairs still avoid every site on the central diagonal interval. Signed quartets preserve three zone totals. Endpoint counts do not bound signed costs.

### Periodic samples and position

[ZoneAlias](ZoneAlias.md) · [Lean](ZoneAlias.lean) · [Nucleus replay](ZoneAlias.log) · [Integer controls](alias145.py)

Disjoint directed swaps preserve all sampled zone phases but can change the product form quadratically. The first moment detects these particular controls. The actual arithmetic estimate remains open.

### Signed cubes and phase derivatives

[ZoneCube](ZoneCube.md) · [Lean](ZoneCube.lean) · [Nucleus log](ZoneCube.log) · [Integer controls](cube146.py)

On the original sites, alternative signs preserve all zone samples and first derivatives at roots of unity dividing 96 while changing the product response. Fixed higher orders are treated by hand. This does not refute a bound for actual Möbius signs.

### Which prime signs can escape the cascade?

[PrimeCube](PrimeCube.md) · [Lean](PrimeCube.lean) · [Nucleus log](PrimeCube.log) · [Integer controls](cube147.py)

Sparse multiplicative twists preserve fixed conductor values and first derivatives across zones. The hand counting argument separates this control class from actual Möbius growth. Uniform cancellation remains open.

### Can complementary blocks bound both signs?

[PrimeGram](PrimeGram.md) · [Lean](PrimeGram.lean) · [Nucleus log](PrimeGram.log) · [Integer checks](gram148.py)

Three disjoint groups with actual Möbius signs give exact balance inside a single residue class. The signed pen can vanish despite a negative self-form. Both determinant estimates remain open.

### What can local projections see?

[CutProbe](CutProbe.md) · [Lean](CutProbe.lean) · [Nucleus log](CutProbe.log) · [Integer checks](probe149.py)

Short equal-phase pairs control the added determinant squares. Identical projections can coexist with quadratic totals under altered signs. The actual signed estimate remains open.

### How many rows can miss a prime sign change?

[RowShadow](RowShadow.md) · [Lean](RowShadow.lean) · [Nucleus log](RowShadow.log) · [Integer checks](shadow150.py)

Sparse multiplicative controls can preserve a prescribed high fraction of rows and fixed conductor readings. The asymptotic construction is a hand argument. Actual Möbius cancellation remains open.

### Can the next conductor see a reversed prime?

[PrimeRead](PrimeRead.md) · [Lean](PrimeRead.lean) · [Nucleus log](PrimeRead.log) · [Integer checks](read151.py)

A centered large-prime measurement detects the previous controls. Cofactor lanes recover a reversal hidden at six. Visibility alone gives no uniform estimate.

### Can a zero at six hide a positive product sum?

[PrimePack](PrimePack.md) · [Lean](PrimePack.lean) · [Nucleus log](PrimePack.log) · [Integer checks](pack152.py)

An actual population with zero residue sums at six has a positive self-form quadratic in the number of prime families. The full signed estimate remains open.

### Where does the positive prime contribution go?

[PrimeReturn](PrimeReturn.md) · [Lean](PrimeReturn.lean) · [Nucleus log](PrimeReturn.log) · [Cross terms](return153.py) · [Mass check](mass153.py)

Classical estimates give a leading signed cancellation pattern for the prime families, also on polylogarithmic residue classes. The finite prefix transfer is formalized. The linear error remains open.

### Real characters and the conductor range

[RealLift](RealLift.md) · [Lean](RealLift.lean) · [Nucleus log](RealLift.log) · [Integer checks](lift154.py)

Real sign characters stabilize modulo 24. The hand argument extends relative compensation to a growing range of dyadic–triadic moduli. The signed remainder at linear scale stays open.

### Balanced exchanges across the conductor grid

[LaneSwap](LaneSwap.md) · [Lean](LaneSwap.lean) · [Nucleus replay](LaneSwap.log) · [Exact experiment](swap155.py)

Two disjoint balanced exchanges preserve every complete lane total yet give a large mixed difference in the product strip. The changed signs are controls. Uniform Möbius cancellation remains open.

### What can sampled lane prefixes miss?

[HiddenCuts](HiddenCuts.md) · [Lean](HiddenCuts.lean) · [Nucleus replay](HiddenCuts.log) · [Exact checks](cuts156.py)

For a subexponential range of sample counts M, the best worst-case ambiguity from signed prefix grids has order n²/M under sign controls. The hand construction starts at the actual Möbius assignment. The controls break multiplication.

### Raw reciprocal cutoffs and disjoint Farey contacts

[RawCut](RawCut.md) · [Lean](RawCut.lean) · [Nucleus replay](RawCut.log) · [Exact experiment](raw157.py)

A shared cutoff forces |4a−3b|=1. A separate application of short interval estimates saves arbitrary fixed logarithmic powers on the large mesh correction for actual Möbius signs. The linear bound remains open.

### Contact density and logarithmically averaged signs

[ContactMean](ContactMean.md) · [Lean](ContactMean.lean) · [Nucleus replay](ContactMean.log) · [Integer checks](mean158.py)

Four affine families give a density formula. The hand transfer of logarithmic Elliott gives equal averaged sign-pattern shares in each fixed cutoff class. The residual-weighted form is open.

### Signed averages of residual-weighted contacts

[OffsetMean](OffsetMean.md) · [Lean](OffsetMean.lean) · [Nucleus replay](OffsetMean.log) · [Integer checks](offset159.py)

The hand argument saves arbitrary logarithmic powers on signed dyadic averages of shared and lone corrections, retaining the inner signs. The coarse term and uniform linear bound remain open.

### Local signed means of weighted corrections

[ShortOffset](ShortOffset.md) · [Lean](ShortOffset.lean) · [Nucleus replay](ShortOffset.log) · [Sliding windows](short160.py)

A short-interval hand transfer controls signed averages above a square-root window length with logarithmic overhead. The pointwise problem remains open.

### Fourier twists on shorter averaging windows

[TwistOffset](TwistOffset.md) · [Lean](TwistOffset.lean) · [Nucleus replay](TwistOffset.log) · [Frequency checks](twist161.py)

The hand argument uses polynomial phases to reach windows above the cube-root scale uniformly over linear twists of the averaging variable. A single cutoff remains open.

### Fixed-degree phases at the integer cutoff

[FloorPhase](FloorPhase.md) · [Lean](FloorPhase.lean) · [Nucleus replay](FloorPhase.log) · [Quadratic experiment](phase162.py)

An integer translation recovers the polynomial phase at a rounded argument. The short-window analytic transfer remains a hand proof.

### Uniform full-band estimate with two twists

[Two twists](TwoTwists.md) derives a stronger exponential constant than a single rectangular prefix estimate using the same zero-free region. Hand proof only. The uniform linear target remains open.

### Sparse exceptional harmonics

[Sparse twists](SparseTwists.md) uses a separate contour height for each harmonic. The hand proof improves the exponential threshold for the full population to about 0.19472. Uniform linear cancellation remains open.

### Short contour detours

[Local detours](LocalDetours.md) improves the exponential threshold for the full physical sum to about 0.28926. Hand proof for review. The uniform linear target remains open.

### Deep physical differences

[Deep digits](DeepDigits.md) gives a full-band threshold near 0.32221 and a combined deep absolute threshold near 0.43381 outside boundedly many exceptional depths. Hand proof for review. Uniform linear cancellation stays open.

### A selected tail below linear size

[Selected tail](SelectedTail.md) controls absolute variation after a small multiplier choice and retains the sparse exceptional polynomial on the original grid. Hand proof for review. The full linear target remains open.

### Prime starts below the square root

[Prime starts](PrimeStart.md) proves a sublinear mean absolute tail for primes in a range below the square root. Hand argument for review. The complementary harmonics and constant remain unpaid.

### Two signed edges on the full strip

[Strip residues](StripResidues.md) isolates same-side nearby zero clusters with exponential threshold 0.42516 for the remainder only. Hand argument for review. The full estimate remains open.

### Opposite signs around large excursions

[Excursion turns](ExcursionTurns.md) bounds signed interval sums and forces comparable opposite signs on both sides of any sufficiently large excursion. Hand argument for review. No existence claim or individual linear bound.

### Pointwise gain on selected ranges

[Scale blocks](ScaleBlocks.md) improves the exponent for every cutoff in selected power ranges. Hand proof for review. The uniform linear estimate remains open.

### A logarithmic band of product rotations

[Product arc](ProductArc.md) prices the transfer from a logarithmic band and shows the wider test is equivalent to a fixed power saving for ordinary Mobius prefixes. Hand proof for review. Neither saving has been established.

### What the narrow band costs

[Corner tail](CornerTail.md) recovers a fixed power saving for ordinary Mobius prefixes from the logarithmic band alone. Hand proof of equivalence for review. The original sum alone is a separate question.

### Signed edge obstruction

[Signed edges](SignedEdges.md) proposes a necessary zero-free condition for a fixed power saving in the single signed reconstruction. Hand proof for review. No existence of near-line zeros or arithmetic saving is claimed.

### Signed edge formalization, partial

[Lean](SignedEdges.lean) and [Nucleus replay](SignedEdges.log) verify six declarations. [The analytic argument](SignedEdges.md) remains a hand proof. The contour-to-witness implication spectralInput and its instantiation for the actual sum remain open in Lean. No power saving is proved.

### Constant signed reconstruction cost

[Signed arc](SignedArc.md) verifies a uniform absolute error of at most two at logarithmic depth for the actual ordered sum. The signed combination remains to be bounded. [Lean](SignedArc.lean) and [Nucleus replay](SignedArc.log).

### Five signed lanes

[Five lanes](FiveLane.md) retains signed cross-block area and bounds the omitted part by block width times population divided by four. Full saving open. [Lean](FiveLane.lean) and [Nucleus replay](FiveLane.log).

### Sparse signed area correction

[Sparse area](SparseArea.md) verifies linear root mean square error with one sampled internal pair per nontrivial cube-root block. The sum itself remains open. [Lean](SparseArea.lean) and [Nucleus replay](SparseArea.log).

### Centered product strip

[Rough strip](RoughStrip.md) removes large collisions with a power-saving error. The centered sum remains open. [Lean](RoughStrip.lean) and [Nucleus replay](RoughStrip.log).

### Separated product factors

[One product](OneProduct.md) absorbs the constant into one factor and restores its reciprocal prefix. The retained sum remains open. [Lean](OneProduct.lean) and [Nucleus replay](OneProduct.log).

### Signed cutoff tests

[Adjacent blocks](SignedPair182.md) distinguish the common term from the corrected differences. The full estimate remains open. [Lean](SignedPair182.lean) and [Nucleus replay](SignedPair182.log).

### A negative direction across scales

[Prime trace](PrimeTrace.md) tests positivity on the span of prime controls. Actual cancellation remains open. [Lean](PrimeTrace.lean) and [Nucleus replay](PrimeTrace.log).

### The common row

[Four-step contraction](CommonRow.md) relates a separate row saving to ordinary prefix cancellation. The combined signed estimate remains open. [Lean](CommonRow.lean) and [Nucleus replay](CommonRow.log).

### The large prime and its cofactor

[Retained sites](Retain.md) survive the separated convolution on a positive fraction of the band. Signed cancellation remains open. [Lean](Retain.lean) and [Nucleus replay](Retain.log).

### Signed return

[Which population offsets the bias?](SignedReturn.md) separates the leading terms from the unresolved remainder. [Lean](SignedReturn.lean) and [Nucleus replay](SignedReturn.log).

### Cube-root cutoff

[Composite controls](CubeCut.md) test how far fresh prime flips determine the signs. The full arithmetic estimate remains open. [Lean](CubeCut.lean) and [Nucleus replay](CubeCut.log).

### Four cube-root cutoffs

[Disjoint populations](Tooth.md) isolate a signed strip response with zero total mass. Recombined cancellation remains open. [Lean](Tooth.lean) and [Nucleus replay](Tooth.log).

### Active twists

[Active prime twists](ActiveTwist.md) balance residue contrasts while leaving the common signed sum open. [Lean](ActiveTwist.lean) and [Nucleus replay](ActiveTwist.log).

### Double frequency

[Leading oscillation](DoubleTone.md) tests a hypothetical finite set of exceptional zeros in the full strip. Conditional hand theorem only. [Lean algebra](DoubleTone.lean) and [Nucleus replay](DoubleTone.log).

### Sparse grouped residues

[Grouped near-one poles](SparseTone.md) retain the signed low boxes with a power saving on the discarded terms only. Hand proof for review. [Lean algebra](SparseTone.lean) and [Nucleus replay](SparseTone.log).

### Signed scale averages

[Scale and direction](ScaleTone.md) improve the pointwise exponential constant and locate small values in every long window. Hand proof for review. No fixed power saving. [Lean algebra](ScaleTone.lean) and [Nucleus replay](ScaleTone.log).

### Nearby frequencies and a converse

[Grouped near-one frequencies](NearTone.md) test a necessary zero-free consequence of a full power saving. Proposed hand argument for review. [Lean algebra](NearTone.lean) and [Nucleus replay](NearTone.log).

### Two moving edges

[Exact scale shift](EdgeShift.md) retains both prefix squares. [Lean](EdgeShift.lean) and [Nucleus replay](EdgeShift.log). Full cancellation remains open.

### Prefix interference control

[Control with fixed prime flips](PrefixTrap.md) separates a small prefix difference from full strip cancellation. Hand argument for review. [Lean lemmas](PrefixTrap.lean) and [Nucleus replay](PrefixTrap.log).

### Global divisor Gram test

[Both signs and exact reconstruction](WeilGram.md) from the full inverse identity. The small-index estimate remains open. [Lean](WeilGram.lean) and [Nucleus replay](WeilGram.log).

### Start at the original GeoGebra pens

[Factorial Oracle to 3D atoms, the inverse and the strip](OraclePath.md). [What the global determinant would prove](GramReturn.md) is a hand argument for review. [Lean](GramReturn.lean) and [Nucleus replay](GramReturn.log).

### Formalization ledger

[Gram and zeta proof coverage](GramLedger.md) records the checked implications and remaining converse.

### Signed dilations

[Signed interference and prime coefficient cost](SignedLift.md).

### Signed pulse interference

[Pulse replacement, joint readings and overlapping bands](Pulse.md).

### Prime reversals and exact hits

[Counting adaptive hits with the original complex pen](PrimeWalk.md).

### Two prime actions and local pairing

[Disjoint opposite signs within prime and residue cells](PrimePair.md).

### Signed interference across parents

[Parent interference and short-run spacing](ParentMix.md).

### Semiprime siblings and large prime gaps

[Sublinear uncovered sibling energy on short runs](SiblingGap.md).

### Opposite singleton signs at two scales

[Scaled prime addresses and the surviving imaginary channel](SingletonGap.md).

### Adaptive hits and sliding windows

[Signed fourth moments and a conditional transfer](HitGrid.md).

### Dyadic hit ownership and prime families

[Disjoint hits and mixed prime families](HitTree.md).

### Four distinct prime families

[A prime spacing bound and a four-family tail test](PrimeBlock.md).

### Prime depth and the Fourier diagonal

[Exact prime depth and RMS reconstruction](PrimeDepth.md).

### Shared prime overlaps

[Degree moments and signed disjointness of large prime factors](PrimeOverlap.md).

### Prime dilation and the short repeated label

[Real boundaries and a conditional prime dilation contraction](PrimeDilate.md).

### Four distinct prime labels

[Lossless comparison of running fourth moments and the signed Q maximum](PrimeLift.md).

### Complementary pairs with a power cutoff

[Disjoint physical quadruples and the signed two-prime correction](PairCut.md).

[Power saving for the shared-site correction](PairRows.md).

### Three pairings and one charge

[Logarithmic saving on the signed blocked configurations](PairCover.md).

### Six edges and the single legal pairing

[All six gcd restrictions and the fourth moment](PairSix.md).

### Prime labels above a growing threshold

[Prime-weighted Fourier rows and the averaged endpoint estimate](LabelTail.md).

### Six turns and four distinct prime parents

[Disjoint physical sites and distinct prime labels by six-turn projection](LabelSix.md).

### Shifted windows and the Fourier pen

[Taper transfer and finite Fourier error](ShiftPen.md).

### Four quarter turns on the frequency diagonal

[A frequency diagonal with no zero or opposite pair](BlockPen.md).

### One local pair coefficient

[One local pair mode with shared endpoints removed](CellPair.md).

### Adjacent halves and prime conflicts

[Adjacent cofactor products and rectangular endpoint subtraction](CrossHalf.md).

### Two sibling pairs at one moving cut

[Independent estimate on two prime sibling pairs](SiblingBox.md).

### One sibling across six placements

[Signed row estimate and independent overlap control](OneSibling.md).

### Prime children and the cubic offset

[Prime floor and leading compensation](PrimeFloor.md).

### Excursions and the reset count

[Logarithmic savings for actual hits using the maximal input](HitStarts.md).

### Two height phases and actual resets

[Exact dyadic count and a low-frequency reduction](HitLens.md).

### Crossing gaps and one triangular width

[Reciprocal length and a signed triangular test](GapMean.md).

### Reversals on adjacent halves

[A sparse one-sided test for actual hits](TurnCost.md).

### Reduced distances across adjacent halves

[A summable error for reduced distances across cuts](CutRatio.md).

### A sieve at the coarse cuts

[Logarithmic extensions for prime and rough entries](RoughCut.md).

### Summing the common divisor first

[A power saving for the density replacement error](CommonCut.md).

### Signed savings at a power cutoff

[A signed estimate via cofactor intervals and Ramachandra (11)](SignedCut.md).

### Averaging both cofactor coordinates

[Retaining both averages in the signed estimate](TwinMean.md).

### Paired rotations and a low frequency square

[Paired shifts with a sharp reduced cutoff](PhasePair.md).

### Diagonal shifts at linear cost

[A shrinking diagonal strip at linear cost](DiagStrip.md).

### Pooling exact common divisors

[A signed estimate through the reciprocal spacing transition](PoolCut.md).

### Fourier readings over disjoint cuts

[Aggregate signed readings at twelve rational turns](GridPen.md).

### One signed budget across the tree

[A telescoping reversal estimate and weighted rank test](TreePen.md).

### Pointwise rank gain and a prime-preserving control

[Pointwise decay and the limits of small prime actions](RankPoint.md).

### Inverse defects on rough parents

[Prime coverage and sparse inverse failures](RoughParent.md).
