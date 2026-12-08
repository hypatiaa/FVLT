# Four-consumer Factorial Oracle Wilson replay

Gemini's staged Scout replay completes the Wilson substitution in the
principal-window route. It adds [HeightDescentMinors](HeightDescentMinors.lean#L284)
to the [published polygon proof and first three patches](../ROUTE.md).
The four compiled consumer sources are
`ConstantCoeffPIterateInvariantDerivationCoord`, `LeWeightOfCoeffPow`,
`FormalGroupCocycleLthPowerCoboundaryModMaximal`, and `HeightDescentMinors`.

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`,
and trust 0 were used. [The joined build](SCOUT_STAGE3_BUILD.log)
checks the principal-window, nonvanishing, sharp band, and Mertens
declarations with the three standard axioms. The [proof-term report](SCOUT_STAGE3_POLYGON_AUDIT_RUN.log)
inspects 59,432 declarations in the polygon-relevant modules, verifies nine
checkpoints, and records three reachable direct polygon calls. The separate
[effective import symbol scan](olean_exclusion_certificate.json) records
183,908 modules and found the old Wilson symbols confined to their two
Mathlib source modules. [Gemini's report](REPORT.md) explains both checks.

The checked route derives nonvanishing inside the proof and assumes
neither RH nor GRH. Alpöge's principal automorphic window supplies the
uniform square-root saving. Independent cancellation from the original
Möbius signs remains open.

The pinned upstream height-descent source is extracted from commit
`a6ac91a412dcbaab31801355ec5707024a71bf65` at `extracted/lean/src/Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.lean`.
Its SHA-256 is `397d784dc54488930e83bc19cf3b5556f3fd668ade7ce7698bde7c9e6791976f`. Apply [the fourth patch](HEIGHT_DESCENT_PATCH.diff)
and compare the result with the supplied source and [release hashes](SHA256SUMS.txt).
Put the resulting module under its canonical path in the same isolated
Lean overlay as the first three consumers. Rebuild it before the three
principal modules and inspect the effective import path in the same order
for the symbol check. The exact kernel-facing audit source is
[StagedWilsonPolygonAudit.lean](StagedWilsonPolygonAudit.lean).
The source reconstruction, hashes, and atlas links were independently
checked at publication using the saved receipts.
