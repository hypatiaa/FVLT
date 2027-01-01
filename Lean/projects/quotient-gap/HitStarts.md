# A logarithmic saving on the actual reset count

[HitGrid](HitGrid.md) · [PrimeFloor](PrimeFloor.md) · [Lean](HitStarts.lean) · [Nucleus replay](HitStarts.log) · [Experiment](starts226.py) · [Integer data](starts226.csv)

**Hand transfer using a named external input.** On (X, floor(√3 X)] for integral X, keep μ on integers coprime to six and zero elsewhere. Reset at absolute height h=ceil(cuberoot X), counting completed runs only. With L=log X, for every fixed B>0,

    p(h) h ≪_B X/L^B,     p(h) h² ≪_B X^(4/3)/L^B.

This improves length counting by arbitrary fixed logarithmic powers. The goal is O(X) in the second estimate, which still requires an order change. No uniformity in B is claimed. No principal window, RH, GRH, assumed hit estimate, favorable stopping time or sign model enters.

## Source and scope

Use Matomäki, Radziwiłł, Shao, Tao and Teräväinen, [Higher uniformity of arithmetic functions in short intervals II, §1.1, (1.5)–(1.7) and the paragraph immediately following (1.7)](https://doi.org/10.1007/s00222-026-01408-6), [preprint p. 5](https://arxiv.org/pdf/2411.05770#page=5), with the progression maximum (1.4). Call the input M. For fixed ε,A>0, X^(1/6+ε)≤W≤X, outside starts of measure O_{A,ε}(X/L^A) in [X,2X], every arithmetic progression inside (y,y+W] has Möbius sum bounded in magnitude by O_{A,ε}(W/L^A).

The authors explicitly state that (1.6) applies with the Möbius substitution. This is a prior-results assertion with a proof indication, not a separately detailed theorem there. We use the conservative 1/6 range, without claiming a new proof of M or relying on the newer 2/15 improvement. The numbered Theorem 1.1(i) alone has the stronger length requirement X^(1/3+ε) and cannot justify the near-cube-root step. Theorem 3.1(ii) counts prime factors with multiplicity across eligible labels and cannot simply stand for the unweighted signal. All arithmetic conclusions below using M depend explicitly on it. The finite charging statements do not.

## One window scale, actual stopping order

Write f for the signal padded with zeros. For integer W define E(W,h) as the number of integer y whose window (y,y+W] contains a subinterval with absolute f sum at least h. Equivalently the range of prefix values on [y,y+W] is at least h. Each integer start contributes a full unit cell of real starts because W is integral. An excursion splits into the two progressions 1,5 mod 6 after clipping to the band. One has absolute sum at least h/2. Thus if the bound in M is strictly below h/2,

    E(W,h) ≪ X/L^A + W.

The additive W counts all starts below X touching the band. No loss for starts above the band and no choice of exceptional set after seeing a run.

For any integer D≥h, the completed intervals (a,b] of length ≤D each supply the h distinct starts a+i−h with 0≤i<h for W=D+h. Each window contains (a,b]. Any two run starts differ by at least h, since each step has magnitude at most one and completed intervals are disjoint. The assigned starts are therefore disjoint. The other runs cost at least D in length. Hence

    p(h) h ≤ E(D+h,h) + Xh/D.

Take D=ceil(h L^B), A=B+2 and e.g. ε=1/12. Then W/L^A=o(h), W≪X/L^B, proving the assertion. This is a counting inference from a deterministic maximal test. No h-fold matching capacity is given to an endpoint. Only the starts are counted. The same argument works at any threshold X^(1/6+δ)≤h≤X^(1−δ) with δ fixed positive and ε smaller than δ.

## A sharper sufficient condition

Long runs of length ≥h² cost at most X in hit energy. Group shorter runs by D/2 < length ≤ D for dyadic D with h≤D<2h². For h≥2 these D are even. Write d=D/2. Two starts in a bin differ by more than d, even with intervening runs in other bins. Assign d starts a+i−d as before. Their windows of width 2D contain the runs. Thus

    p(h) h² ≤ X + Σ_D 2h² E(2D,h)/D.

Each run belongs to one bin. Measurements at separate widths may overlap, and are upper counts only. For example a sufficient tail is E(2D,h) ≪ X (D/h²)^(1+δ) for any fixed δ>0 by a geometric sum. The top width then needs only a trivial bound. M does not supply this tail, either at its smallest widths where a log is insufficient or at larger ones where the threshold falls below its supplied bound.

There is no general converse for bounded walks. Move from zero to h−1, then alternate between h−1 and 1−h by unit steps. There are no hits but every interior window of length 4h contains a full traverse of size 2h−2≥h. Thus for D=2h with h dyadic the budget can fail arbitrarily badly. This control is not a Möbius counterexample.

## Fourier consequence and five sectors

For W in [X^(1/6+ε),X^(2/3)], the same M gives an arbitrary fixed log saving simultaneously on subintervals for the original pen exp(π i s x) when s/2=a/q+β, q≤L^K and W|β|≤L^K for fixed K. Split by residues modulo lcm(6,q) after clipping. The rational phase is constant on each progression. Partial summation costs at most 1+2π W|β| per progression since the sum of successive absolute phase differences is bounded by the total traversed parameter times 2π. The total factor is O(L^(2K)), absorbed by enlarging A. This works also for reversed orientation. No union bound over turns is necessary. For real W the same statement holds directly with real starts.

Outside the exceptional set the maximum pen magnitude is O(W L^(2K−A)), and everywhere it is ≤ceil W. Its fourth moment with dy/X is consequently

    ≪ W⁴ ( L^(8K−4A) + L^(−A) + W/X ).

Taking A arbitrarily large extends the [PrimeFloor](PrimeFloor.md) five integrated proportions (1,−4,6,−4,1) with arbitrary fixed logarithmic accuracy to the same lower width at zero frequency. Indeed the global prime number theorem and the earlier tangent bound give fourth norm of the prime count ≫ W/L, and the displayed estimate makes the ratio of the signed fourth norm to this norm smaller than any fixed inverse log power. The previous Hölder argument then applies, including its O(L²/W) endpoint correction. There is no prime lower bound asserted away from zero. Above X^(1/3+ε), the prior unrestricted-turn estimate is stronger.

## Verification

Lean on Nucleus checks the slot injection, containment, two-lane inequality, length and scaling arithmetic, moment addition, dyadic counting and scalar reverse example. The translation from actual walks, external analytic statement, frequency argument and asymptotics are hand work. Run python starts226.py > starts226.csv with NumPy. A pair of monotone queues computes each full prefix range, checked against direct enumeration at X=1000. All runs are recomputed on each control. Permutation and clustering preserve the supported sign counts. The oscillator preserves only support.

At X=1000000, h=100, the arithmetic gives 26 hits with six short. At D=8192 the two runs in the bin use 8192 distinct starts among 456828 qualifying starts. The oscillator has zero hits and 747236 qualifying starts there. These are exact integer checks, not evidence of an asymptotic exponent. The next issue is the tail of excursions at intermediate widths, where a second-moment or fourth-moment maximum needs quantitative power decay. No implication to uniform W or independent cancellation has been established.
