# Where do the two raw cuts meet?

[Lean](RawCut.lean) · [Nucleus replay](RawCut.log) · [Exact checks](raw157.py) · [Previous ambiguity result](HiddenCuts.md) · [Arithmetic input route](RealStartsAudit.md)

## Exact contact law

Take n≥10 and the squarefree sites V coprime to six in (n,√3 n]. Let f=μ on V and zero elsewhere. Set F(t)=Σ_{i≤t} f(i), S=Σ f(i). For each site a use the raw integers

    L(a)=floor(3n²/(2a)),    U(a)=floor(4n²/(2a)).

The [prefix identity](PrimeReturn.md) gives W(f)=S²+Σ f(a)(F(U(a))−F(L(a))). Keep the raw arguments even where F is constant. Clipping first can collapse many different cuts into one.

For T=3n² or 4n², two sites a<b with equal floor(T/(2a)) and floor(T/(2b)) satisfy T(b−a)<2ab. Since ab≤T they must be consecutive, impossible for odd sites. So each map is injective.

If L(a)=U(b)=t then |4a−3b|=1. Here is a direct proof. The floor relations imply 4at<3b(t+1) and 3bt<4a(t+1). Also 3(t+1)>2b by b²≤3n², and t>6. Thus 3b<5t and the relations give |4a−3b|<5. The difference is odd and prime to three. Equivalently a/b and 3/4 have determinant ±1. This is necessary. The floors still have to agree.

In fact 3a<4n+2<3b by the determinant, a≥n+1 and 4b≤7n. Each contact therefore uses two different sites, and injectivity plus separation prevents any site appearing in another contact. This does not remove the other boundary reading of either site, or spend either endpoint as a second match.

For any common prefix approximation G, put R=F−G. At a shared t the error contribution is exactly (f(b)−f(a))R(t). Equal signs cancel and opposite signs double the reading. A lone t contributes its single signed term. The distinction is at the boundary, with the total square still present.

## Actual arithmetic improves the worst-case mesh error

This is a hand transfer from an unconditional external theorem. Choose an integer H with n^(1/3+ε) ≤ H ≤ n/4 for fixed sufficiently small ε>0. Use G(t)=F(t−(t mod H)), meaning round down to the preceding multiple of H. More generally the subtracted prefix can be any integer cutoff in [t−H,t]. For every fixed A>0,

    Σ_{a∈V} ( |R(U(a))| + |R(L(a))| ) ≪_{A,ε} nH/(log n)^A.

The same estimate holds if summing absolute lane errors over all unit residues for every q=3·2^j ≤ (log n)^B, j≥1, with constants also depending on fixed B. These are overlapping observations charged in the error bound, never additional endpoint matches.

Use Matomäki, Radziwiłł, Shao, Tao and Teräväinen, [Higher uniformity II, Theorem 3.1(i)](https://arxiv.org/pdf/2411.05770v2#page=26) at zero twist with the [progression maximum (1.4)](https://arxiv.org/pdf/2411.05770v2#page=3). Take X=n/2 and n, and exponent D>A+B+3 (take B≥0). The interval length meets the theorem's hypotheses. For large n the unit cells [t−H,t−H+1) of all raw cutoffs are contained in [n/2,2n]. Every real start in such a cell gives exactly the same integer window (t−H,t]. Within that window the portion above the chosen cutoff intersected with the band and one unit class is an arithmetic progression, or empty. Nonsquarefree terms already vanish. For the full input take the two residues modulo six.

If no good start exists in a cell, the whole unit of measure lies in the union of the two exceptional sets. The cells are disjoint for distinct t. Hence there are O(n/log^D n) bad integers. RawCut.count charges each at most once per boundary. On a good cell the error for each progression is O(H/log^D n), and on a bad one it is at most H. Sum over sites, then over at most O(log^(B+1) n) lane observations. RawCut.transfer and RawCut.both give the finite integer versions of these summations (one may floor real bounds before use).

Thus in the overlapping range of [HiddenCuts](HiddenCuts.md), with M comparable to n/H, actual Möbius signs beat the n²/M ambiguity of arbitrary signs by every fixed logarithmic power. For instance take H near √n and M near √n for the arithmetic estimate alone, outside the earlier lower construction's range. The cost is still above n, and the coarse form S²+Σ f(a)(G(U(a))−G(L(a))) still needs its own estimate. No principal window, original bound, RH or GRH was assumed. The input theorem cannot simply be applied to an arbitrary survivor mask g.

## Exact checks

The script uses actual signs and integer prefixes. Counts of shared and equal-sign contacts do not depend on H. At H=24 the last three columns add to W.

    n          |V|    shared   equal      W     coarse   shared error    lone error
    900         201       38      18     254       246             4             4
    10000      2222      381     184    1346      1482            32          −168
    100000    22254     3902    1913   15929     16147          −128           −90
    1000000  222518    39207   19800 −115046   −114014           −22         −1010

These are finite identities, not tests of asymptotic onset. Lean and leanchecker on Nucleus checked proximity, exceptional counts, conditional error transfer, the two-boundary triangle inequality, determinant and side separation. The short-interval application and Python runs are separate. A remaining arithmetic target is the joint signed sum of the lone and doubled readings at small scales together with the coarse term.
