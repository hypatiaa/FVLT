# The normalized top floor over Liu’s selected finite places

Scope is the nonzero top quadric of norm \(-N\) in §§10.2–10.3 and 13.2–13.3. This construction uses no RH or GRH hypothesis.

## The place set and the local charts

Lean constructs \(T\) as a conjugation-stable finite set of actual finite places of the input CM number field. It takes the supports over \(M,N\), the basis and inverse basis coefficients, the finite ratios, and the chosen class representatives and inverses. It proves the support assertion away from \(T\) and groups the actual completed fields by conjugation orbit. Each orbit has one or two places. The element \(-N\) remains nonzero in the orbit product, and the original valuation integer rings in that product are open. [Place support and orbit partition](TopPlaceIndex.lean) · [Actual completion rings](CompletionTopTypes.lean)

CM conjugation preserves the valuation after moving to the conjugate place. Lean proves this on integral elements by transporting ideal powers, then extends it to fractions and to the completed fields. Thus a two-place orbit has a split ring equivalence to two copies of one completion, with equality of the integral tests in both coordinates. [Completed conjugation and split pairs](ConjugateCompletion.lean)

The split and nonsplit constructors work on the same original Gram equation. They construct sigma-finite measures, prove right invariance under the inverse orbit action, and retain the exact chart measure of their branch. In the split case the Hermitian Gram calculation gives the actual vector–covector chart and sends the second matrix factor to the inverse transpose. The common full-measure domain is that the original marked hyperbolic coordinate is a unit. In the split case both scalar components must be nonzero. In the field case nonzero is equivalent to being a unit. [Split witness](SplitTopPlace.lean) · [Nonsplit witness](ActualNonsplitTopPlace.lean) · [Common unit-pivot domain](UnitPivotPlaces.lean)

## The original mass-one compact and floor

In the matrix model, \(G_n\) fixes the marked vector and \(K_T\) preserves the original glued integral lattice in both directions. The normalization cell has exactly the image \(K_T\cap G_n\). Compactness and openness of the cell follow from compact-open valuation integers and the closed embedding of the original matrix stabilizer. The cell is invariant under inversion. [Integral stabilizer](CompactIntegralCell.lean) · [Literal Gram group and terminal stabilizer](ActualTopGram.lean) · [Local inverse orbit](LocalTopOrbitSection.lean)

Lean proves that any supplied sigma-finite terminal right Haar with mass one on that cell equals the constructed normalized Haar. Using the product of the local chart measures, the top-floor theorem proves \(h_\nu\), the original convolution formula on its conull unit-pivot domain, right invariance of the floor, and recovery of the same \(\nu\) from the mass-one stabilizer tube. The floor theorem is specialized to the actual finite-place completions and their valuation integer rings. [Haar uniqueness and original convolution](TopFloorNormalization.lean) · [Top floor and quotient recovery](ActualTopFloor.lean) · [Unit-pivot top floor](UnitPivotTopFloor.lean) · [Completion specialization](CompletionTopInstance.lean)

## Remaining specialization

The semilocal theorem proves \(h_\nu\) from the local chart witnesses. The final arithmetic instance still needs the starred and measured family aligned with Liu’s marked Gram matrix and Borel lifts. At a split pair the completed conjugation and valuation-ring map are available. At a fixed place the missing arithmetic step is the unramified quadratic identification over the completion of \(E^+\), with its trace-one integer and the prescribed Haar basis. Compactness of the actual valuation integers is also explicit in the final specialization. The terminal projection and global Weil identity in (26) are separate steps.

[Original place choice and normalization, Liu §§10.2–10.3 and 13.2–13.3](https://arxiv.org/pdf/2611.38136v1#page=76)

## Nucleus replay

Lean 4.35.0 and Mathlib v36 at `56a00585`. The warnings-as-errors build and independent kernel replay passed for all 254 declarations across 14 modules, with zero unsafe or partial declarations. The axiom audit uses only `propext`, `Classical.choice`, and `Quot.sound`. [Replay receipts](evidence) · [Package hashes](SHA256SUMS.txt)

