# From prime autocorrelation to the actual signed form

[Lean](PrimeBridge.lean) · [Nucleus replay](PrimeBridge.log) · [Exact arithmetic](prime129.py) · [Weil comparison](WeilMasks.md) · [Isolated rectangle](IsolatedClock.md)

**Status.** Exact assembly to AxisDepth.mass. Two independent estimates remain open for the proposed model. No use of the original bound, principal-window estimate, RH or GRH. No claim of verification of the external GLn project.

## 1. What the external statement would have to supply

The pinned [Primes.Weil and Primes.WeilInequality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Defs/Code.lean#L41-L49) use shifts by a prime class times an inverse flow parameter. In each prescribed neighborhood one can choose a continuous, compactly supported nonnegative balanced bump. The estimate is eventual for that bump, with a weighted prime sum bounded above by its main term plus a square-root error. The [height argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L8-L84) precedes [optimization](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Integrals.lean#L103-L127). The earlier WeilMasks.exactTest shows why assuming the two optimized crossing estimates would already encode our bound.

Take squarefree sites coprime to six in (n,√3 n], with any fixed subset retained. The theorem uses a Finset V of retained sites, so deletion means omission. The numerical tests below use the full population. Put K(t)=1 plus the indicator of 3n²<2t≤4n².

## 2. Which shifts actually carry the mass?

Put one copy at a and the reflected copy at 1/b. For positive integer t>1 the multiplicative autocorrelation at ratio t has no same-copy contributions because all ratios there are below two. The only possible direction gives ab=t. To read signs with nonnegative point masses, keep the original and reflected copies of each sign in separate channels. For each sign pair, take the union of the indicated original and reflected channels. Its ratio-t count gives precisely the corresponding sign-pair count. Add equal signs and subtract opposite signs. This is an identity of finite point counts, not the GLn integral.

* **blind, vanish, recoverMass.** Every unscaled prime reading is zero. The composite readings C(t)=Σ_{ab=t} μ(a)μ(b) recover W=Σ C(t)K(t) exactly.
* **common, cover.** If a common dilation sends m and k to primes p and q, then mq=kp. Coprime composite products cannot share it. A set of pairwise coprime composite products requires at least its cardinality in exact dilation labels. For instance, pairing distinct primes in the band into disjoint pairs gives such products. This handles the orientation that sends products to primes by a common factor.
* **Scope.** GLn permits shifted and smoothed readings. Neither the identity shift nor point masses exhaust that freedom. A dilation t↦t/r is an arithmetic device. In the scalar equation p/z=t it would require z=1/r, outside a large positive scale. Do not substitute r for z without proving an orientation and normalization change. No impossibility theorem for the whole GLn route follows.

## 3. Exact prime reindexing

For each product t choose its largest prime p and set r=t/p. For every representation ab=rp by squarefree sites,

    μ(a)μ(b) = λ(ab) = −λ(r),

where λ is Liouville. PrimeBridge.actual proves this directly with Mathlib. Thus every row R(r)=Σ_{t owned by r} C(t)K(t) has one sign, even when a and b share a prime. Consequently Σ|R(r)| is the unsigned mass and is at least |V|². The cancellation must take place across r. Unique ownership charges each ordered term once. There is no use of separate endpoint matching credits. The decomposition itself is not a disjoint matching.

**assemble, padded.** For every finite product cover T and every set R containing its owner image, W=Σ_{r∈R} R(r), allowing extra zero rows. This is an equality with AxisDepth.mass, not a fitted proxy.

## 4. A testable sufficient route

The following model is specified without using W. Work on the full band. Let P(b) be the largest prime factor, with P(1)=1. Enumerate u squarefree and coprime to six, b in V, and k≥5 with n<uk≤√3 n, k>P(u), k≥P(b). Use r=ub. The summand is

    −μ(u)μ(b) K(rk) × (1 if k=P(b), otherwise 2).

Using the prime indicator at k gives the exact rows. When k is prime, uk is a valid site and contains the largest prime. If only one endpoint contains k, the factor two represents both orientations. If both do, the loop itself visits both orientations, or one diagonal. For a retained subset add the condition uk in V on prime terms and specify any extension of its selection rule before modeling composite k.

Replace the prime indicator by the number of primes ≥5 in the full dyadic interval [2^j,2^(j+1)) containing k, divided by 2^j. Call the resulting rows B(r). Include all model rows even when the true row is absent.

| Obligation | Required uniform estimate | Standing |
|---|---|---|
| Signed main term | absolute value of Σ B(r) ≤ Cn | Open. Includes the cofactor signs. |
| Prime replacement | Σ abs(R(r)−B(r)) ≤ Dn | Open. Stronger than a signed error estimate. |
| Assembly | norm of AxisDepth.mass ≤ (C+D)n | Proved conditional on the preceding inputs by sufficient. |

The dyadic model is a proposed independent benchmark. Its arithmetic construction and the argument identifying the prime loop are hand deductions checked on the cases below. Lean's sufficient theorem accepts any model. Setting B=R would move the original problem into the first input. A GLn-based derivation still needs a uniform family of permissible tests, conversion of the prime weights and main terms, both signs of error, and a total bound after all shifts, truncations and smoothing. These are missing parts of a proposed derivation of the inputs, not extra conclusions of the cited source.

## 5. Integer and rational checks

The script independently compares the product loop and prime loop row by row. The last column is rounded for display only.

n | sites | actual rows | Σ abs(R) | W | Σ B | absolute row error / n
---|---:|---:|---:|---:|---:|---:
40 | 9 | 11 | 115 | 39 | 2349/64 | 0.296
900 | 201 | 727 | 58574 | 254 | 29583/64 | 1.974
2000 | 447 | 2244 | 288456 | 252 | 512149/2048 | 3.830
6400 | 1421 | 12559 | 2921876 | −36 | −13837753/2048 | 8.418

The cost at 6400 is 110338391/2048. These samples neither prove nor refute a uniform constant. A priority for testing is to keep signed replacement errors together across adjacent cofactors before taking absolute values. Any revised method must exhibit an independent saving and retain every ordered term exactly once.
