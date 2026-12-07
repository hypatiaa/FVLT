# FVLT Fourier transport through IAS toric monomials

The divisor inputs use FVLT's `DivisorAtlasV1.Divisor N` and `encode`. The latter reads the bounded prime-factorization vector of each divisor. The Fourier readout uses the published `FourierHelix.phase`. That phasor takes angles in units of π, so the adapter supplies twice the lifted turn.

- `finiteFourier_fvlt_change` transports an arbitrary finite list of weighted divisors through an integral additive equivalence. The phase precomposes with the inverse, and the coefficients stay attached to their terms.
- `finiteFourier_ias_monomial_change` uses the actual IAS `ToricChart.monomial` over any fields in the chart's universe. It transports that readout by the same inverse map.
- `phaseChart_monomial_sum` applies the imported IAS `monomial_sum` to a chart datum whose monomial homomorphism is the FVLT phasor.
- `finiteFourier_in_ias_charts720` evaluates the complex sum for arbitrary weighted FVLT divisors of 720. It uses the IAS monomial readout before and after the shear. In the two-variable part of the change, `(i,j)` becomes `(i+j,j)` and the lifted phase `(a,b)` becomes `(a,b-a)`.
- `fvltSquarefreeFaceIso` specializes the divisor–face order isomorphism to the existing FVLT divisor type. `fvlt_moebius_face_sign` gives the arithmetic Möbius sign on each corresponding interval.

The two IAS chart data carry complex phase characters. The wall, smoothness, and compatibility hypotheses of desingularization lie beyond the monomial transport result. A square-root estimate across denominators still requires a separate argument.


## Where it fits

On the Möbius–Betti route, the squarefree part of the FVLT divisor lattice is the
face poset of the nonnegative orthant on the prime coordinates. For squarefree
$d\mid e$, `moebius_quotient_eq_sign` evaluates the quotient sign as
$(-1)^{|\operatorname{supp}(e)\setminus\operatorname{supp}(d)|}$.
`arithmetic_moebius_divisor_interval_sum` proves
$\sum_{d\mid k\mid e}\mu(k/d)=\mathbf 1_{d=e}$ on that Boolean interval.
[SquarefreeFaces.lean](SquarefreeFaces.lean)

On the Fourier route, the transported sum is the same sum in the new
coordinates, provided each coefficient follows its address and the phase is
pulled back by the inverse coordinate change. This can simplify the readout
before the analytic estimate. The sum across the growing denominator band
still requires a uniform bound with its original Möbius signs and denominator
weights.

## Dependencies and replay

- FVLT `0e7e99b561a1f56677f480f00b3ef162d50fd5ef`. [Divisor encoding](https://github.com/hypatiaa/FVLT/blob/0e7e99b561a1f56677f480f00b3ef162d50fd5ef/Lean/projects/kernel-port/FVLTDivisorAtlasV1.lean#L8) · [Lean 4.33 FourierHelix port and JointCompat](https://github.com/hypatiaa/FVLT/tree/0e7e99b561a1f56677f480f00b3ef162d50fd5ef/Lean/projects/pen-gauss-joint-433)
- IAS mirror `6658b17c23c2751d3e9affd7ec9cafe98db6a798`, Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [ToricChart definition](https://github.com/CBirkbeck/resolutionOfSingularities/blob/6658b17c23c2751d3e9affd7ec9cafe98db6a798/Desingularization/WeakFactorization/Wall/GradedExtensionsAndWalls.lean#L112) · [IAS monomial_sum](https://github.com/CBirkbeck/resolutionOfSingularities/blob/6658b17c23c2751d3e9affd7ec9cafe98db6a798/Desingularization/WeakFactorization/WallCharts/ToricLogCharts/BasisMonomials.lean#L23)

From the isolated IAS checkout, with its pinned Mathlib cache available, build the imported module and run Lean against a writable copy of this package. The project directory includes the exact FVLT dependency sources used in the replay.

```bash
lake build +Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisMonomials
lake env bash /path/to/ias-toric-fourier-transport/replay-bridge.sh
```

The targeted IAS import built successfully on Nucleus. The joined Lean 4.33.1 replay then passed with `--trust=0`. The receipt records the source hashes, exact dependencies, and axiom checks. The general IAS transport uses `propext` and `Quot.sound`. The joined complex 720 theorem, the monomial-sum specialization, and the FVLT squarefree-face results use `propext`, `Classical.choice`, and `Quot.sound`. [Joined replay](JOINED_REPLAY.txt)
