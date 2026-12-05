# Measured pivot charts for Liu’s top quadric

Liu’s §§10.1–10.3 uses the measure on a fixed Hermitian norm fibre in the original glued Gram coordinates. The Lean modules here prove the local split chart identities, the measurable gluing and product constructions, and a direct invariance argument for the fixed split fibre. None of these theorems assumes RH or GRH.

## Measured overlap and exceptional set

On an overlap, write the norm equation as $au+bv=c$ with $a,b\ne0$. The pivot solving $u$ has weight $|a|_{\rm Haar}^{-1}$ against Haar in $v$. The pivot solving $v$ has weight $|b|_{\rm Haar}^{-1}$ against Haar in $u$. The substitution $u=-(b/a)v+c/a$ contributes $|a/b|_{\rm Haar}$ to the pushforward. The two factors give exactly $|b|_{\rm Haar}^{-1}$. Lean proves equality against all nonnegative measurable tests and then equality of measures on the common parameter domain. [Split pivot overlap](SplitPivotOverlap.lean)

In the split vector–covector model, $Q(x,y)=\sum_i x_i y_i$. Every point with $Q(x,y)\ne0$ has a live $x_i$. Lean constructs the corresponding solved-normal chart, its inverse on the fibre, and its inverse-modulus weighted measure. In rank at least two the marked pair term is $t_1s_2+t_2s_1$. Each scalar coordinate hyperplane is null for the chart gauge, including when the zero coordinate is the solved one. In that case, almost every $x$ leaves a second nonzero coefficient, and the exceptional condition is a singleton in one of the free $y$ coordinates. The nullity proof for an individual split chart also allows norm zero. [Split null exceptional set and cover](SplitPivotNull.lean)

A compatible countable chart family glues by summing its restrictions to the disjoint first-cover pieces. The resulting measure restricts to the input measure on every chart and gives the complement zero mass. Lean also proves that compatible transports on the chart intersections give invariance of the assembled measure. [Measure assembly](PivotMeasureAssembly.lean)

## Invariance from a norm shell

At norm $\beta\ne0$, normalize the vector–covector pair by $N_\beta(x,y)=(x,\beta Q(x,y)^{-1}y)$ on a nonzero norm shell. This commutes with the split action $(x,y)\mapsto(Ax,(A^{-1})^{\mathsf T}y)$. Both the ambient additive Haar and the norm shell are invariant. Lean proves that the pushforward is invariant on the fixed norm fibre itself. The nonnegative Haar disintegration holds for arbitrary nonnegative measurable tests, which permits comparison of whole measures. [Fixed split-fibre invariance](SemilocalInvariantHaar.lean) · [Nonnegative disintegration](PivotShellGauge.lean)

On a live split affine pivot the coefficient depends only on $x$, while the remainder is linear in the free covector. Hence the normalization multiplies all the free covectors by $\beta/s$. If its Haar modulus is one, product Haar in the free covectors and the inverse pivot weight both stay fixed. Lean checks the actual coordinate deletion and permutation of the original product Haar, then proves that each indexed gauge equals the same ambient pushforward divided by the shell mass. Thus the indexed measures agree on overlaps and the prescribed gauge is invariant under the split unitary action. The final instance takes a positive finite Haar shell with unit-modulus ratios and measurability of the pivot density as explicit inputs. [Normalized shell Jacobian](SplitPivotNormalized.lean) · [Ambient chart transport](SplitPivotAmbientChart.lean) · [Indexed gauge equality and invariance](SplitPivotGaugeAssembly.lean)

## The exact semilocal obligation

Lean identifies the norm fibre in the original glued chart measurably with the product of the fibres of its local factors. It constructs the measure by taking the product and transporting it back. Any finite union of local null exceptions stays null there. The product theorem supplies the input $h_\nu$ of floorMeasure_right_invariant from invariant local measures and the compatibility of the actual orbit maps with the factor actions. The respective measurable orbit sections may be chosen independently. [Semilocal measure and right invariance](SemilocalInvariantHaar.lean)

Liu allows nonsplit unramified quadratic factors in $T$ as well as split factors. For a nonsplit factor the fixed-field scalar changes the Hermitian norm by its square. Lean proves the exact shell-to-gauge identity given a measurable choice $c(s)$ with $c(s)^2s=\beta$ and the weighted Haar preservation of the free-coordinate scaling. The next local lemma is to supply these inputs for Liu’s trace chart, prove the marked-pivot locus null there, and match its measure to the original glued lift. The concrete orbit-map identification, including the mass-one compact stabilizer, then has to be applied to the product of those local measures. The product theorem provides the assembly step of $h_\nu$, with its local inputs explicit. The full instance of $h_\nu$ and equation (26) remain open. [Fixed-field scalar normalization](QuadraticPivotNormalize.lean)

[Liu §§10.1–10.3, pp. 75–79](https://arxiv.org/pdf/2611.38136v1#page=75)

## Nucleus replay

Lean 4.35.0 with Mathlib v36 revision 56a00585 compiled all nine modules with warnings treated as errors. The independent kernel checker replayed all 132 declarations. The receipts report zero unsafe or partial declarations. The only axioms used are propext, Classical.choice, and Quot.sound. The source contains no proof placeholders.

- SplitPivotOverlap and PivotMeasureAssembly establish measured overlap and patching.
- PivotShellGauge, SplitPivotNormalized, and QuadraticPivotNormalize establish the exact shell transport.
- SplitPivotNull, SplitPivotAmbientChart, and SplitPivotGaugeAssembly apply the chart arguments to the split norm.
- SemilocalInvariantHaar constructs the fixed split-fibre invariant measure and proves the product and floor invariance theorems.

[Individual build logs and replay receipts](evidence) · [Source and evidence hashes](SHA256SUMS.txt)
