# Recovering the Möbius population in a Type II comparison

[Lean](TypeTwo.lean) · [Replay](TypeTwo.log) · [Exact integer test](type97_check.py) · [Data](type97.csv) · [Previous comparison](CompareArc.md)

## A collision and a missing population

Both $55\cdot91$ and $65\cdot77$ are 5005. The first factor pair has residues $(1,1)$ modulo six and the other $(5,5)$. All four factors have Möbius value +1, but $\mu(5005)=1$. Counting both pairs at unit weight gives 2. Moreover, no pair with both factors greater than one represents a prime.

The checked construction sums signed coefficients over each product fiber before measuring its energy. Product endpoints occur once in the grouped sum. Individual factors can occur in several products and sliding windows can overlap. This does not construct a matching of disjoint factor endpoints.

## Exact repair

Use Dirichlet convolution $*$, its identity $\delta$, the constant-one function on positive integers $\zeta$, and $u=\mu\,1_{[1,U]}$. Put $v=\mu-u$ and $b=\delta-u*\zeta=v*\zeta$. Both $v,b$ vanish through $U$. From $\mu*\zeta=\delta$,

$$\mu=2u+v*b-(u*u)*\zeta.$$

Above $U$ the first term drops out. The two remaining terms give exact weights even at primes and nonsquarefree products. In Lean, fullWindows proves recovery for every start in $[X,2X]$ when $U\le\lfloor X\rfloor$, $h\le H$ and the product cap covers $\lfloor 2X\rfloor+H$. This is a separate algebraic decomposition, with no claim that the coefficient bounds in the paper follow automatically.

## Signed interference

Let $A,D$ be the two real residue vectors for the short sum minus $h/H$ times the long sum, contributed respectively by $v*b$ and $-(u*u)*\zeta$. The exact condition for the correction to lower or preserve energy is

$$2 A\cdot D\le -\|D\|^2.$$

The principal and sign characters modulo six give $S_1+S_5$ and $S_1-S_5$. Squaring and adding gives twice the original energy with the zero mode retained. Each character factors across a rectangle. The integrated transfer needs the joint bound for both characters along with the long reference estimate. No principal-window estimate, original cancellation bound, RH or GRH is used.

## Worked checks

The script uses $h=32,H=128$ and integer starts $X\le t<2X$. All energies are multiplied by $H^2$. These 23 scale and cutoff cases test finite algebra only.

| X | U | Large energy | Correction energy | Signed cross term | Total |
|---|---|---:|---:|---:|---:|
|128|5|16604160|1349632|739328|18693120|
|900|5|123457536|10469376|−18878464|115048448|
|900|11|102230016|49788928|−36970496|115048448|

The 128 case was selected after searching for a positive cross term. At 900 the sign stays negative while the net effect reverses between cutoffs. Changing the cutoff redistributes energy and leaves the full sum invariant.

## Where the analytic work remains

[Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Lemma 3.5(i) and (3.7)–(3.12)](https://arxiv.org/pdf/2411.05770v2#page=29) compare two lengths by bounding products of Dirichlet polynomials. The finite character split identifies the twists to test. Applying the lemma would require a suitable block decomposition and checking both twisted coefficient hypotheses, including (3.5), and controlling the cost of recombination. The partner contains a truncated divisor sum, so transferring a bound for the Möbius factor to the partner without proof would be unjustified. The analytic comparison and uniform pointwise bound on $W(g)$ remain open in Lean.
