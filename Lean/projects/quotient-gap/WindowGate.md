# Successive synchronized bands and the rows they change

[Previous construction](TwinRise.md) · [Lean](WindowGate.lean) · [Nucleus replay](WindowGate.log) · [Exact passes](gate_check.py) · [Table](gate.csv) · [Independent check](gate_direct.py)

**Result.** At a fixed cutoff, arbitrarily many balanced passes with bounded total overlap per row change the sharp form by O(n). The same holds under a linear total incidence allowance. Neither estimate supplies an independent bound for the remaining form. With disjoint sites alone even the boundary energy can be of order n³ for actual Möbius readings. This last statement concerns energy, not a lower bound for the signed form.

## What a pass can see

Take V to be the squarefree integers coprime to six in (n,√3 n], f=μ on V and D=#V. Use the full ordered form

    W(f) = Σ f(a)f(b)(1 + [3n² < 2ab ≤ 4n²]).

Use lower sites X in (9n/8,2n/√3), upper sites Y in (3n/2,8n/(3√3)), and C=V outside X and Y. The addresses 4x,3y lie in I=(9n/2,8n/√3). A slot selects x,y of the same sign s. Each pass has equally many positive and negative slots. Pair opposite signs within X and separately within Y. All sites in all passes must be distinct. Slots can overlap in address space. The estimates allow the more general situation where only the union is balanced.

Let g vanish on deleted sites and agree with f elsewhere. For each a put t=6n²/a and d_i(a)=[3y_i ≤ t]−[4x_i ≤ t]. The previous two kernel readings sum to 3+d_i(a). Hence the total row response is

    B(a) = Σ_i s_i d_i(a).

It vanishes unless t lies in I, equivalently

    a ∈ J = V ∩ (3√3 n/4,4n/3).

J is contained in C. Comparing the initial and terminal forms directly by EdgeFilter.expand gives

    W(f)−W(g) = 2 Σ_{a∈J} μ(a) B(a).

The factor two comes from the two orientations. There is no repeated payment for a removed site. In particular the changed interaction on the selected sites themselves is zero in aggregate.

## What the signed form retains

Write A, B₀, C₀ for the signed totals on X,Y,C respectively and M for their sum. Let P count the signed strip only on C × C, with the diagonal included. For a vector w equal to f or g put

    H_w(t) = Σ_{y∈Y, 3y≤t} w(y) − Σ_{x∈X, 4x≤t} w(x).

Both within-band products miss the strip. Every X × Y product lies strictly between 27n²/16 and 16n²/9 and hits the strip. For each complementary row the strip contribution from X and Y is A+H_w(t). Consequently

    W(w) = M² + P + 2AB₀ + 2AC₀ + 2 Σ_{a∈C} μ(a) H_w(6n²/a),
    2W(w) = 3M² − (M−2A)² + 2P + 4 Σ_{a∈C} μ(a) H_w(6n²/a).

M, A, B₀, C₀ and P are all invariant. Even the last sum is fixed off J. Each entry of J × J has kernel two since (3√3/4)² > 3/2 and (4/3)² < 2. The signed terms must be kept together. Dropping M² or taking absolute values term by term would change the problem.

## What no reuse does and does not buy

Let k(a)=Σ_i |d_i(a)| count split slots and T=Σ_{a∈J} k(a). Then

    |W(f)−W(g)| ≤ 2T,      Σ B(a)² ≤ Σ k(a)².

Bounded k suffices for linear cost and energy. More generally, if the sum of the address widths |4x_i−3y_i| is O(n), then T=O(n). Indeed each slot has at most 1 + (8/27)|4x_i−3y_i| integer rows by subtracting the reciprocal thresholds and using the lower end of I. There are at most D/4 opposite slot pairs. This gives a sufficient transfer criterion independent of the number of passes.

Every progression of these passes leaves C intact. Even the fixed subinterval (n,1.1n) has linearly many sites by the elementary counting argument in TwinRise. Hence a terminal support bound of O(√n) is impossible for this rule. This statement allows signed cancellation within C. Whenever T=O(n), the two linear estimates for W(f) and W(g) imply each other. To prove either one independently still requires a signed arithmetic estimate.

## An obstruction with actual signs

Use the following four open address intervals in units of n. Each pass takes one previously unused site in each.

|Address|Interval|Sign|
|---|---|---:|
|4x|(4.51,4.52)|+1|
|3y|(4.54,4.55)|+1|
|4x|(4.57,4.58)|−1|
|3y|(4.60,4.61)|−1|

Each pass has two separated slots. There are at least c n passes for some c>0 and all sufficiently large n by applying the two-sign counting proof in TwinRise to the four fixed intervals divided by their multipliers. Each row with t/n in (4.52,4.54) contributes −1 to B per pass. There are at least c' n such rows by the same counting argument. After h passes the energy is at least c' n h², giving cubic growth for h proportional to n. It is at most D h² here. Distinct sites across passes do not prevent coherent addition at the cuts. A large energy could still have small correlation with μ on J.

## Exact tests

Run python -B gate_check.py beside grid_check.py. The short variant scans unused addresses separately by sign, closing a slot at the first available pair of types and balancing the lists by truncation. Within each sign the slots of one pass are disjoint. The two signs may overlap, causing at most two split slots per pass per row. The stack variant uses the four windows above. All calculations are integer.

At n=1000000 there are 222518 sites, 201457 in C and only 10421 in J. The original W is −115046.

|Method|Passes|Removed|Peak load|T|Energy|W(g)|
|---|---:|---:|---:|---:|---:|---:|
|Short|6|18044|8|17332|32836|−115686|
|Stack|359|1436|359|1983057|648739825|−92176|

The independent trial-division test checks the block expansion by direct ordered pairs in 325 cases including threshold controls. At n=900 the masses are −5,2,−8 and P=69. The last sum before doubling is 2, giving W=254.

Lean verifies the finite algebra, localization under the stated support hypotheses, incidence bound, survivor inequality, plateau estimate and two-way transfer. The interval partition, counting proof, application to the arithmetic population and numerical tests are separate. No principal-window bound, RH, GRH or assumed original cancellation is used. The uniform residual estimate remains open.
