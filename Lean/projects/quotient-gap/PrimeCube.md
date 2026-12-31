# A sparse change of prime orientations escapes any fixed cascade

[Lean](PrimeCube.lean) · [Nucleus replay](PrimeCube.log) · [Integer example](cube147.py) · [Four-site identity](ZoneCube.md)

**Scope.** A fixed finite cascade of conductor values and first derivatives, even augmented by coprime multiplicativity and all fresh prime flips up to n/7, cannot imply a common linear bound for the controls below. This leaves open the actual Möbius estimate, a cascade growing with n, and any argument retaining additional information such as the full matching history.

Take squarefree sites coprime to six in (n,√3 n]. Sum g(a)g(b)K(a,b) over ordered pairs with K=1 plus the indicator of 3n² < 2ab ≤ 4n². Start at μ. For each test choose a finite prime set P and use the global function

    g_P(a) = μ(a) ∏_{p in P, p divides a} (−1).

This function is multiplicative on coprime inputs. The selected primes are exceptional by construction. In particular g_P(p)=+1 there. Each test may use a different P at each n.

## Construction

Fix q=3·2^j, j≥1. Each group has positions t,t−h,t−k,t−h−k with distinct positive shifts divisible by q. In units of n use

    group      top t           both shifts
    low      (1.156,1.158]    (.010,.022]
    middle   (1.301,1.303]    (.010,.038]

Use primes for top and bottom and seven times primes for the other two sites. This gives signs −,+,+,−. Allow the reverse pattern in the middle. All sites stay within their own diagonal zone since the lowest middle site exceeds 1.225n. Only two tops across the two groups receive the extra unit of K.

Select the underlying prime of each site, dividing by seven where appropriate. For 1.11n < 7p ≤ 1.39n, any visible multiple rp satisfies 5 < r < 11, leaving only 7 by coprimality to six. For p>n only p itself can appear. Thus every chosen prime controls one site and distinct sites have distinct primes. Use disjoint groups and exchange signs in the two pairs along h in each group. No endpoint is spent twice in a configuration. The four configurations are alternative tests of the same support.

By [ZoneCube](ZoneCube.lean) each change preserves the signed count and first position moment per residue per zone and hence pen values and first derivatives at every q-th root, including every earlier conductor. The two pairings within each group also conserve global imbalance. For m low groups and k middle groups with top changes 2 and 2σ, polarization gives

    W(both) − W(low) − W(middle) + W(original) = 8σmk.

The constant kernel drops out. The strip sees the product of the two total top changes in both orders. In particular some changed W differs from the original by at least 8mk/3. Neither sign of this mixed difference alone determines the sign of W.

## Exact integer replay

Run python cube147.py alongside [omegaLocal.py](omegaLocal.py). The script enumerates the band multiples of every selected prime, checks disjointness and the two moments, then computes W independently by prefixes.

    n        q  σ   m    k   original     low    middle    both     mixed
    100000   6  +   7   15     15929    16589    14897    16397       840
    100000   6  −   7    2     15929    16589    16117    16665      −112
    1000000  6  +  75  140   −115046  −135958   −99362   −36274     84000
    1000000  6  −  75   27   −115046  −135958  −114642  −151754    −16200
    1000000 96  +  58  111   −115046  −132490   −96266   −62206     51504
    1000000 96  −  58   27   −115046  −132490  −115010  −144982    −12528

## Hand argument for abundance at fixed q

Restrict h,k to disjoint open subintervals of their ranges of positive relative width. Take t,h,k congruent to 1,0,0 modulo q and to 1,−6,−6 modulo 49 for the forward pattern or 7,1,−1 modulo 49 for the reverse. These prescriptions are compatible. Substitute these fixed residues plus 49q times three independent integer variables. Divide the two specified positions by seven. The four resulting integer affine forms have pairwise nonparallel linear parts. All values are units at 2,3,7. At any other prime ℓ the four forbidden hyperplanes cover at most 4/ℓ of the space. Pairwise intersections have relative size 1/ℓ² outside finitely many primes, giving normalized local factors 1+O(ℓ⁻²) there. Thus their product is positive.

Apply [Tao and Teräväinen, Theorem 1.6](https://arxiv.org/pdf/2107.02158#page=5) to these fixed forms on the convex box of volume comparable to n³. Each form is positive and comparable to n. The von Mangoldt weighted count has positive main term of order n³. Proper prime powers contribute at most O_q(n^(5/2) log^5 n) by fixing one value and counting O_q(n²) solutions. Dropping the logarithmic weights gives at least c_q n³/log⁴ n prime groups for sufficiently large n. Fixing one endpoint costs at most O_q(n²) groups, so greedy packing yields at least c′_q n/log⁴ n disjoint groups per region.

Thin to m=k=floor(n/log⁵ n). At most 8m prime signs change, all above n/7. The mixed difference divided by n grows without bound. This rules out a uniform O(n) estimate across this class without assuming any estimate for the original W, the principal window, RH or GRH. It does not give a single fixed exceptional prime set working at every n.

## Verification boundary

Lean and leanchecker on Nucleus verified the cofactor restrictions, twist multiplication, conditional growth and single-prime evaluation, and product inequalities. The packing argument and application of the prime-counting theorem are hand mathematics. The integer runs are separate finite checks. The next arithmetic question is how the required negative orientations at the large primes control the signed strip response after the smaller-prime cancellations.
