# Square-root cancellation

The dyadic Möbius band is $V(X)=\sum_{X/2<n\le X,\ (n,6)=1}\mu(n)$. The independent uniform estimate $|V(X)|\ll_\varepsilon X^{1/2+\varepsilon}$ for every $\varepsilon>0$ remains open in this work. Lean proves that this estimate implies RH. [Band implication](../farey-character-bridge/CrystalBridge.lean#L823) · [Proof Atlas collection](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/square-root-cancellation/)

## What can be removed from the signed band?

- Prime switches and equal-probe pairing. Lean proves the switch identities, componentwise cancellation of paired teeth at every spin, and a square-root bound for the single surviving partners at the band endpoints. The sum of the unmatched large labels and all small labels remains a signed estimate. [Prime-switch proofs and replays](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/f15717af48d2c600adfe26ac08a50b0b22d46504/proof-atlas/evidence/prime-switch)
- Signed prime-cofactor convolution (Stage 2). Lean proves `(μ * Λ) n = -μ(n) log n`, the exact dyadic identity `logBandSum X = -signedCofactorSum X`, the Abel equivalence `SignedCofactorCancellation ↔ BandCancellation`, and the linear lower bound `≥ X / 12` on termwise `√(X/d)` error across `(d,6)=1` cofactors (`10^3 .. 10^7` scan in `evidence.json`). [Stage 2 convolution and blowup barrier](prime-convolution-stage2/README.md) · [Lean source](prime-convolution-stage2/PrimeConvolutionStage2.lean)
- Proper-divisor payments and shell reductions. The short sum and diagonal obey square-root bounds. Further identities isolate the remaining signed term and give equivalent shell estimates. [Divisor-pair proof](../divisor-pair/README.md) · [Band payment](../mobius-band-payment/README.md) · [Second divisor transfer](../second-divisor-transfer/README.md) · [Signed shell and RH](../hard-pair-bridge/README.md)
- The $3\times5$ diamond. The ×5 arrows in the figure illustrate the mixed difference. The measured unsigned saving on the smaller window, 18,793,612, came from the ×3 edges at $j=1$. The uniform off-diagonal rate and the density contribution are open. [Diamond proofs and finite measurements](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/c29d79b235f6cdef757ff10fac37fad93f702806/proof-atlas/evidence/four-correlation-shell/DIAMOND_ATLAS_20261201.md) · [Four shell-weighted correlations](../four-correlation-shell/README.md)

## How far does the quotient walk reduce the square-shell interior?

On $B^2\le X<(B+1)^2$, the common interior consists of denominators $L<n\le B^2$ with $L=\lfloor((B+1)^2-1)/2\rfloor$. The Lean development writes its actual Möbius sum as an ordered divisor-pair sum and replaces the lower quotient by a half quotient. For $u=\lfloor B^2/(ab)\rfloor$, the reduced weight uses $C(u)-C(\lfloor u/2\rfloor)$, where $C$ counts integers coprime to six. The replacement error is $O_\varepsilon(B^{1+2\varepsilon})$. The signed sum of **all** reduced quotient classes still needs the same bound.

| Result | Lean source |
| --- | --- |
| Signed divisor-pair identity for the actual common interior | [QuotientInterior](quotient-walk/QuotientInterior.lean#L245) |
| Uniform error in the lower-endpoint replacement | [QuotientStrip](quotient-walk/QuotientStrip.lean#L93) · [QuotientHalf](quotient-walk/QuotientHalf.lean#L38) |
| Quotient-class isolation and the opposite signs of the $5p$ and $35p$ moves | [QuotientCells](quotient-walk/QuotientCells.lean#L57) · [QuotientFamilies](quotient-walk/QuotientFamilies.lean#L118) · [QuotientVariation](quotient-walk/QuotientVariation.lean#L61) |
| Prime supply and eventual lower bounds $B^2/(1000\log B)$ downward and $B^2/(3000\log B)$ upward | [QuotientPrimeSupply](quotient-walk/QuotientPrimeSupply.lean#L129) · [QuotientGrowth](quotient-walk/QuotientGrowth.lean#L10) · [QuotientPNT](quotient-walk/QuotientPNT.lean#L9) · [QuotientUnconditional](quotient-walk/QuotientUnconditional.lean#L9) |
| Fixed-window weighted and reciprocal prime limits, giving a $3/7$ limit for the $35p$ upward payment divided by the $5p$ downward payment | [QuotientWindowLimit](quotient-walk/QuotientWindowLimit.lean#L146) · [QuotientRepayment](quotient-walk/QuotientRepayment.lean#L122) · [QuotientLogWeight](quotient-walk/QuotientLogWeight.lean#L9) · [QuotientRepaymentLimit](quotient-walk/QuotientRepaymentLimit.lean#L18) |

The large variations are sums of the magnitudes of separately signed increments. The $3/7$ limit compares two fixed-window families. Controlling cancellations across the whole signed walk is the remaining interior problem.

## What does the reverse rank-10 exchange preserve?

Policy 3 retains every policy-2 matching certificate. Lean proves this inheritance and the optimality test using an equally sized matching and vertex cover. The Scout sweep gives finite evidence over 80,000,001 cutoffs. A uniform bound remains open. [Lean source and replay](rank-transport/README.md) · [Proof Atlas evidence](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/policy3-hall-sweep/)

## Where do the other RH-scale criteria enter?

- Farey rank displacement. The rank energy agrees with the coherent arithmetic energy up to its explicit normalization. Cluster merging and reflection track which errors survive. [Franel energy identity](../farey-character-bridge/FranelEnergy.lean#L12) · [Farey merge](../farey-merge/README.md) · [Prime character energies](../farey-prime-character-energy/README.md)
- Crystal and Vernier. The explicit divisor-crystal strings provide finite fixtures. The exact three-tooth identity and Dirac kernel estimate give a separate route to the band through a uniform rank bound that remains open. [Crystal strings](../crystal-strings/SCD_9_7j_1_L01_L03_V1.lean#L370) · [Three-tooth identity](../farey-character-bridge/ThreeToothVernierBridge.lean#L437) · [Dirac estimate](../farey-character-bridge/VernierPairingDirac.lean#L679) Lean also identifies the maximum radius matching with the binomial matrix rank and its unmatched count with the Dirac nullity. The uniform surplus estimate remains open. [Vernier coupling and replay](../vernier-coupling/README.md)
- Conductor energy and the rosette. Lean identifies exact conductor energies and relates their growth to RH. The small-prime rosette supplies continuous-arc and finite-clock criteria. Their uniform estimates are open. [Conductor energy](../conductor-energy-bridge/README.md) · [Small-prime rosette](../small-prime-rosette/README.md)

## Check the source and replay

The 14 Lean files in [quotient-walk](quotient-walk/) retain the checked source bytes. From that folder, `sha256sum -c SHA256SUMS.txt` verifies the [manifest](quotient-walk/SHA256SUMS.txt). The original runs used Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. [Half-endpoint replay](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/31bfdbcdce46e9c3d402a3b38a1beaf0ed490311/proof-atlas/square-root-cancellation/quotient-walk/QUOTIENT_HALF_REPLAY.txt) · [Variation replay](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/31bfdbcdce46e9c3d402a3b38a1beaf0ed490311/proof-atlas/square-root-cancellation/quotient-walk/QUOTIENT_JOINT_REPLAY.txt) · [Repayment replay](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/31bfdbcdce46e9c3d402a3b38a1beaf0ed490311/proof-atlas/square-root-cancellation/quotient-walk/QUOTIENT_REPAYMENT_REPLAY.txt)

Build from a pinned checkout of the canonical Proof Atlas repository. Its root includes the Lean toolchain and Lake dependency pins. The replay compiles the byte-identical sources in a temporary directory, audits the theorem axioms, and runs Lean’s kernel replay. The canonical package includes the checked [DivisorPower source](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/31bfdbcdce46e9c3d402a3b38a1beaf0ed490311/proof-atlas/square-root-cancellation/quotient-walk/DivisorPower.lean) and [Verified source](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/31bfdbcdce46e9c3d402a3b38a1beaf0ed490311/Verified.lean).

```sh
git clone https://github.com/hypatiaa/arithmetic-fourier-rh.git
cd arithmetic-fourier-rh
git checkout 31bfdbcdce46e9c3d402a3b38a1beaf0ed490311
lake exe cache get
lake build ArithmeticFourierRH
python proof-atlas/square-root-cancellation/quotient-walk/replay.py
```

The replay accepts `MATHLIB_PACKAGES`, `LEAN_BINDIR`, and `VERIFIED_BUILD` for a prepared installation. The compiled `Verified.olean` digest can vary across fresh builds. [Canonical replay instructions](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/31bfdbcdce46e9c3d402a3b38a1beaf0ed490311/proof-atlas/square-root-cancellation/quotient-walk#reproduction)
