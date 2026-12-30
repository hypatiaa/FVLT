# Successive conductors on the signed clock

**Open.** Adjacent conductors sometimes reinforce on the actual refreshed Möbius population. There is no automatic alternation. The independent global cost estimate below is sufficient and unproved. We use no original form bound, principal-window input, RH or GRH.

## From site labels to exact fractions

Use the [ranked clock](OrientedClock.md), frozen before removal, and its mask H. Each squarefree site a coprime to six in (n,√3 n] supplies a single tick J(a) carrying g(a)=μ(a) or zero after disjoint deletions. Write X for this array on N=6q ticks, q a power of two, M=ΣX and D=ΣX². We seek a bound for

    W = M² + Σ_{a,b} g(a)g(b) H(J(a)+J(b)).

The target uses the real part of the squared complex coefficient. Absolute square would replace the sum of addresses by a difference.

For d=3·2^j dividing N put r=N/d. Fold X by summing inside each residue class mod d to get Y_d. Fold H by averaging over the r translates of that class to get A_d. Define

    P_d = Σ_{s,t mod d} Y_d(s) Y_d(t) A_d(s+t).
    C_3 = P_3 − M²/3,       C_d = P_d − P_{d/2} for d≥6.
    W = 4M²/3 + Σ C_d.

Averaging the Fourier character over the translates kills it unless its exact period divides d, by a geometric sum. The only active nonconstant periods are 3 times powers of two. Thus C_d is the exact conductor contribution. At d≥6 use the **same** Y_d on both sides of the subtraction. The mask for C_d is

    (A_d(t) − A_d(t+d/2))/2.

Counting whole turns of the window gives an efficient formula. Write B_d for the indicator of cyclic distance below d/3, half at equality. For r=1 we retain the original narrow mask. For r=6l+2 we have r A_d = 2l + B_d. For r=6l+4 we have r A_d = 2l+2 − B_d. Indeed the count is the number of integers in a translated interval of radius r/6, with half endpoints. Removing the l whole units of radius on each side leaves radius 1/3 or 2/3. In the latter case count the complement of radius 1/3 inside two turns. This is why the coefficient can alternate while the measured correlation itself changes sign. One cannot reuse the previous folded signal at the new period.

## Worked example at n=900

N=3072, M=−11. The full population has D=201. The [refresh rule](GapRefresh.md) leaves D=91. Each entry below is the exact sum of the displayed conductors, before the constant term.

|Conductors|Full|Refresh|
|---|---:|---:|
|3072 and 1536|325/8|195/4|
|768 and 384|1655/32|699/16|
|192 and 96|−321/128|−123/128|
|48 and 24|1381/512|615/512|
|12 and 6|253/2048|−59/1024|
|3|61/6144|143/3072|
|Sum|278/3|278/3|
|Constant|484/3|484/3|
|W|254|254|

The top two refreshed contributions are 51/2 and 93/4, both positive. At 192 and 96 they are 25/32 and −223/128. Neither pair represents additional available sites. At n=200000 the two top refreshed contributions instead have opposite signs, −8349 and 40825/4. The full and refreshed W there are −4276 and −3539. Equality at 900 is not a general rule.

## A global test with one budget

The [candidate GLn crossing argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L65-L80) uses two shifted tests, controls their heights and uses a separate aggregate inequality before rescaling. The [integral comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Integrals.lean#L103-L120) then chooses a gain. We adapt the ordering of those steps. Their hypotheses have not been established for the ranked clock.

For every divisor d define U_d=Σ Y_d²/(N/d). This is the energy of the orthogonal projection to d-periodic arrays. By subtracting the projections to proper divisor spaces, the exact-period energy is

    E_3=U_3−U_1,
    E_d=U_d−U_{d/2}−U_{d/3}+U_{d/6} for d≥6.

Indeed each Fourier line survives with coefficient one exactly at its own period. Hence Σ E_d ≤ D on the active conductors. Pair from the top down without overlap, leaving a singleton if necessary. For block i put a_i=Σ C_d, e_i=Σ E_d. Put the entire 4M²/3 into a_top and give e_top a further D as an explicit normalization allowance. This is a second D in the inequality, not an additional endpoint match. Then Σ e_i ≤ 2D. Drop zero-energy blocks, whose signal contribution vanishes. The empty population is trivial.

    B = sup over all real gains t_i of Σ (2 t_i a_i − t_i² e_i)
      = Σ a_i²/e_i.
    |W| ≤ D+B/2.

The maximum occurs at t_i=a_i/e_i. Constant gains +1 and −1 give the conclusion. An independent O(n) bound on B would suffice. This is stronger than a test with just the two constant gains. The zero mode is charged once so the highest pair may offset it. No bound for B is inferred from W. Separately, transferring an estimate from refreshed to full still requires controlling the change.

## Evidence

[Exact records](successive.csv) · [Python and NumPy](successive_check.py) · [Lean](SuccessiveClock.lean) · [Nucleus replay](SuccessiveClock.log)

Columns C_d and C_previous hold successive signed contributions. E_block excludes the top allowance. The cost column includes it. The table uses integer folds and rational costs for seven n values, each full and refreshed. Every layer is compared to a floating DFT and every total to direct integer row sums. For refreshed n=900, 5000 and 200000, B/n is approximately 0.55309, 0.06344 and 0.41129. These are diagnostic values only.

Lean checks the half-turn algebra, complement, paired scaling, reinforcement, telescoping, energy split and quadratic gain inequalities including the conditional transfer. The identification with the period projections and the interval counting argument are hand proofs. The next missing input is a bound on the joint gain functional for the actual arithmetic signals, with the signs inside each block retained.
