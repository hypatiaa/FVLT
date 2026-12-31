# Removing 2 and 3 with a finite threshold

[Lean](LanePeel.lean) · [Kernel replay](LanePeel.log) · [Abel transfer](LaneAbel.md) · [Source interface](PartnerBand.md)

Fix a real frequency t. Let $f(n)=\mu(n)e^{-it\log n}$ and $g(n)=f(n)\chi_3(n)$, where the real character modulo three is zero on multiples of three and takes values 1 and −1 on the other two residues. Suppose both prefix sums through n have magnitude at most $Mn$ for every $T<n\le N$. Choose $N\le3^J T$.

For either residue 1 or 5 modulo six, the unweighted twisted prefix through b, for $b\le N$, satisfies

$$
2|P_r(b)|\le5Mb+(J+2)T.
$$

The first channel removes 2 and then 3. The second already vanishes on multiples of 3 and removes only 2. At each step the multiples of p correspond bijectively to indices through the floor of b divided by p. Repeated prime factors vanish by squarefreeness. The coefficient at 2 switches sign in the second channel. Half the sum or difference of the resulting channels gives the desired residue.

Halving costs at most $2Mb+T$. Removing 3 after 2 costs at most $3Mb+(J+1)T$ because each triadic depth can incur another small-scale remainder. These are upper bounds, with no claim of optimality.

Taking prefix differences and applying Abel summation on $U\le a<b\le N$, $b\le2a$, yields PartnerBand.Source at

$$
V=\frac{15M}{2}+\frac{(J+2)T}{U+1}.
$$

The bound applies to each t with the two inputs at that same frequency. A whole frequency band requires uniform inputs there. For instance, at $N=1800,T=30,U=900$, take $J=4$. The additive allowance alone is $180/901$. This illustrates the cost of stopping early.

Within a single prime split the multiples and remaining sites are disjoint. Recursing through overlapping prefixes uses triangle inequalities with explicit costs, without producing a disjoint matching of original factors. Both prefix savings, the numerical saving needed by Moving.product and the global signed estimate remain open. No original bound, principal window, RH or GRH enters the proof.
