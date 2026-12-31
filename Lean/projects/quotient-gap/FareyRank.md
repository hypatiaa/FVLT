# What Bézout separates in the FVLT band

[Lean](FareyRank.lean) · [Replay](FareyRank.log) · [Exact enumeration](rank125.py) · [Weil crossing comparison](WeilMasks.md)

The phase viewer uses reduced fractions with denominators dividing an exponent plus one. Three orders (2,2,2) give just 1/2 and zero contacts. Farey contact means absolute determinant one. The following construction imports that contact rule into a different address space. Its denominators are reduced site values. It does not identify the viewer's orders with those values or assume the geometric Bézout bound in GLn.

## Lift and paths

Take distinct squarefree sites a,b coprime to 6 in (n,√3 n]. Write g = gcd(a,b), u = a/g and v = b/g. Neither divides the other since the larger is less than twice the smaller. Choose the unique 0 < r < u with rv ≡ −1 mod u and put s = (1+rv)/u. Then 0 < s < v and us−rv = 1. This proves existence by elementary modular inversion. Both fractions are reduced and the directed edge

    (g,r/u) → (g,s/v)

increases by 1/(uv). Reflection and reversal give the swapped pair. The tag and denominators recover both original sites.

With the left vertex fixed, two right sites differ by a multiple of the left site, hence coincide by the band width. Reflection gives incoming uniqueness too. Thus the finite graph consists of paths. For two successive edges with denominators x,y,z and numerators r,s,t the two determinants give x+z = y(xt−rz). The multiplier is strictly between 1 and 4 by the band limits. Oddness excludes 3. Hence each path visits an arithmetic progression of original sites.

For fixed g the real incidence columns are independent. A nonzero dependence would have a least source among its nonzero coefficients. No nonzero edge enters it and only one leaves it. Apply separately for each tag.

## What fails under projection

At n = 900 the contacts 150/901 → 151/907 → 152/913 have determinant one. The signs are +,−,+. Both products are negative and both use 907. In fact every site occurs as source and target |V|−1 times each. The projection to original vertices takes the swapped columns to negatives of one another. Its rank for nonempty V is exactly |V|−1, since all differences have sum zero and the differences from one fixed vertex span this hyperplane. Counting the extra product-strip weight as a duplicate column would already introduce dependence upstairs.

The lift accounts for each ordered term once, with its weight as a scalar. It gives no disjoint matching on the original sites. Incidence rank is unchanged if every sign is set to +, in which case the total is at least |V|². This control tests the geometric inference only. The uniform signed Möbius estimate remains open. A transfer still requires independent quantitative control of the two weighted crossing excesses.

## Exact integer enumeration

n | sites | edges | lifted vertices | paths | longest in edges | weighted diagonal | W
---|---:|---:|---:|---:|---:|---:|---:
40 | 9 | 72 | 132 | 60 | 4 | 11 | 39
900 | 201 | 40200 | 71280 | 31080 | 23 | 254 | 254
2000 | 447 | 199362 | 353552 | 154190 | 40 | 562 | 252

Lean checks the narrow-band uniqueness calculation, the odd progression argument, the abstract incidence theorem under strict increase and source uniqueness, and the two concrete determinants and progression. The modular construction, graph application and projected rank argument above are hand deductions. The table and signs are Python checks. Neither RH, GRH, a principal window estimate nor a prior W bound enters these calculations.
