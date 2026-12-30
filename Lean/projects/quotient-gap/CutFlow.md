# What opposite crossings save across widths

For the full Möbius population on n < x ≤ √3 n coprime to six, write f for the original weights, g for survivors of [gap refresh](GapRefresh.md), and p = f−g. Let D be the smallest total distance pairing the positive and negative sites of p once each. For every translated [physical strip](PhysicalFold.md) the hand estimate is

    |B(p,f)| ≤ 2D,      |W(g)−W(f)| ≤ 96n + 4D.

It uses no bound on the original form, principal window, RH or GRH. This complements the [ranked estimate](RankTail.md) when D is small. Its linear growth for the full input remains open.

## The exact discount

Orient every removed arc from positive to negative. At the unit cut just after t write a_t and b_t for the rightward and leftward crossings, summed over all widths and sweeps. Write P(t) = Σ_{x≤t} p(x). Then P(t) = a_t−b_t. Each arc contributes its length to the sum of both counts. Consequently

    D = Σ_t |P(t)| = original span − 2 Σ_t min(a_t,b_t).

Indeed any pairing costs at least the absolute net flow at every cut. Match the ith positive in increasing order to the ith negative in increasing order. The two lists on the left of any cut then occupy initial segments of indices. Their symmetric difference has size exactly |P(t)|, so this one pairing attains every lower bound simultaneously. Each endpoint occurs once. The sorted pairing only measures the same p. The original refresh arcs remain the witness for the [removed-square bound](RemovedBand.md), with no assumption that the sorted arcs satisfy refresh spacing.

## A uniform two-boundary test

Write r(x) = Σ_y K(x,y) f(y), where at zero shift K = 1 + 1[3n² < 2xy ≤ 4n²]. At any physical translation the window boundaries are fixed positive product thresholds. For adjacent x and x+1 in the band, the full range of products has maximum to minimum ratio at most

    √3 n (n+2)/(n+1)² < √3 < 16/9.

In the log phase 4 log(product)/log(16/9) plus a constant this spans less than four. Three consecutive boundary phases span at least six, so at most two thresholds occur. At a threshold c, a y can change its reading only if xy ≤ c ≤ (x+1)y. Two affected sites y₁ < y₂ would have x(y₂−y₁) ≤ y₁, hence y₂−y₁ < 2 since y₁ ≤ √3 n and x > n. Distinct sites coprime to six are at least two apart. Each threshold therefore costs at most one, including half weights at equality.

Thus |r(t+1)−r(t)| ≤ 2. Extend the last reading constantly. Summation by parts gives

    B(p,f) = Σ_t P(t) (r(t)−r(t+1)).

Apply the triangle inequality and W(g)−W(f) = W(p)−2B(p,f). Probability averages of translations inherit the same bound. A difference of two averages costs at most twice as much, including consecutive physical conductor bands. Removal widths and conductor indices are different variables.

## A limitation and a worked test

The selected-subset substitution in [GapRefresh](GapRefresh.md) already obstructs an automatic linear D. On the isolated recursive group all endpoints are removed. The signed integral of its normalized prefix is (2k+5)/1000 at depth k before perturbation. Its absolute integral is at least that large. For each fixed k the finitely many endpoint perturbations can preserve the refresh decisions and change this integral by less than 1/1000. Thus D/n can grow arbitrarily large on selected inputs even after optimal rematching. This leaves the full Möbius input unresolved.

At n = 200000 the 13621 original pairs cost 52614. Within-width cancellation saves zero. Combining widths saves 4900, leaving D = 47714. The absolute cut readings sum to 18599 while the signed mixed reading is −483. The removed square is −229, so the change is +737, from −4276 to −3539. At n = 900 the span falls from 182 to 178 and the mixed reading is 2. The removed square 4 offsets it exactly.

The [script](cut81_check.py) checks the endpoint partition, sorted length, prefix, boundary increments and reconstruction at zero shift for [seven inputs](cut81.csv). [Lean](CutFlow.lean) and [Nucleus replay](CutFlow.log) verify the finite cut algebra, summation by parts and conditional transfer. The sorted realization, threshold geometry and asymptotic discussion are hand arguments. A next test is whether the signed prefix and the actual boundary increments compensate even where absolute flow is expensive. The full initial W(f) also needs independent control.
