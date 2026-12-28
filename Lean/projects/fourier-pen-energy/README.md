# Fourier pens, signed packets and energy doubling

The independent square-root estimate for the signed band remains **open**. These finite statements and conditional bounds do not assume RH, GRH or a principal-window estimate.

## What to check first

[ClockHalf](ClockHalf.lean) evaluates the reflected cosines and two defects at the actual clock position s = 1/2. [EnergyDoubling](EnergyDoubling.lean) supplies the polynomial identity. For unit radius, zero carrier and symmetric weights (a,b,a), let c = cos(5πs/6). At half-integer ticks, cos(7πs/6) = −c. The reflected product minus the doubled energy becomes

    (b² − 4a²c²)² − (b − 2a + 4ac²)².

The unit triple and (1,−2,1) give zero identically, as do their negatives. At s = 1/2 the triple (−1,1,−1) gives −4√3, while (−1,−2,−1) gives 8√3. These triples can be read by hand as μ(k) and M(⌊30/k⌋) for k = 5, 6, 7. Lean evaluates the specified weights. The clock theorem does not identify an arithmetic row with a pen or prove a bound for the aggregate sum.

[Joint](Joint.lean) and [Actual](Actual.lean) use the Mertens weights of the finite shell calculation itself. They give opposite signs for the mean interference at consecutive cutoffs. [Moves61](Moves61.lean) bounds changes under an injection, leaving the absolute size of the surviving charge to control. [Control61](Control61.lean) makes the nonzero frequency estimate conditional on a kernel bound.

## Routes and scope

- **D60 · Seven endpoints and a shortage**. At height 3009 there are too few endpoints to pay every charge in disjoint groups of four. A prime with nonzero remainder cannot share an address with a different member under the stated packet conditions. [Capacity60](Capacity60.lean), [Prime60](Prime60.lean).
- **D60 · Four endpoints and reuse**. The packet at 1409 exposes endpoint reuse. The absolute-value bill and the positive-part bill have different normalizations. The last step checks a separate collision at clock two. [Four60](Four60.lean), [AddressAudit60](AddressAudit60.lean).
- **D60 · Address collisions and the wheel**. The wheel bound requires the stated congruence and divisor limits. The two finite clock examples do not imply a supply of disjoint matches at other heights. [D60Address](D60Address.lean), [Hit60](Hit60.lean), [Hit61](Hit61.lean).
- **D61 · Removing opposite pairs**. Removing two opposite contributions preserves the sum but changes the separate charges. The interval criterion tests whether both charges vanish. [Change60](Change60.lean), [Ledger61](Ledger61.lean).
- **D61 · Paying once per endpoint**. The bound 3x controls changes in the fee under the injection hypothesis. It does not bound the initial fee or the surviving signed mass. [Budget61](Budget61.lean), [Moves61](Moves61.lean).
- **D61 · Wilson completion**. At frequency zero the original sum survives. At nonzero frequency the cost estimate assumes the stated bound on the Kloosterman sums. [Completion61](Completion61.lean), [Control61](Control61.lean).
- **D61 · Two checks of the pooled charge**. These are separate formalizations of the algebra. They do not establish a uniform bound for the exceptional zero frequency. [D61Combined](D61Combined.lean), [D61Audit](D61Audit.lean).
- **Masked Fourier data · The missing constant**. A constant shift can hide from centered observations. Recovery requires a valid anchor or another constraint. The vote is a finite control on 32 words. [Mask61](Mask61.lean), [Alias61](Alias61.lean), [Range61](Range61.lean), [Support61](Support61.lean), [Vote61](Vote61.lean).
- **Conductor 385 · Five sites**. The examples separate changes that a readout detects from changes that preserve its value. They test a finite model of the conductor family. [Family](Family.lean), [Wheel](Wheel.lean), [Blind](Blind.lean).
- **Conductor 385 · Magnitude and mean**. The centered projection loses the constant direction. An independently known zero entry can restore it. [Magnitude](Magnitude.lean), [DC](DC.lean).
- **Seifert orbits · Returning and cancelling**. An orbit return or a shared Hopf position does not determine the signed weights. The final inequality counts how much must remain after removing a zero sum. [PanelOrbit](PanelOrbit.lean), [SeifertPen](SeifertPen.lean).
- **Lissajous · Changed windings and zero ticks**. The common divisor governs the paired windings. The energy formula sums over a complete period under the stated exclusions. [LissajousGCD](LissajousGCD.lean), [Tick](Tick.lean), [Energy](Energy.lean).
- **Hopf crossings · Which contribution survives?**. Opposite outer phases can leave the center intact. In the shell 26 example the remaining expression is a Möbius sum. [IntegerCrossings](IntegerCrossings.lean), [Centers](Centers.lean), [Across](Across.lean).
- **Ramanujan shells · Complementary pairs**. The four unit residues split into two pairs. Equal unit weights give an odd-tick identity. Arithmetic weights require a separate calculation. [RamanujanShells](RamanujanShells.lean), [ShellSeed](ShellSeed.lean).
- **Ramanujan shells · Eight weighted amplitudes**. Each of the eight formulas uses three moments of the same input weights. The last statement averages the interference over all four unit anchors. [Weighted](Weighted.lean).
- **Ramanujan shells · Actual Mertens rows**. The cross term takes both signs at cutoffs 6 and 7. The remaining squared moment needs an independent bound. [Actual](Actual.lean), [Joint](Joint.lean).
- **Energy doubling · Clock 5 against clock 7**. The normalized unit comb doubles at half ticks. At s = 1/2 the actual cosine gives defects −4√3 and 8√3 for the two specified weight triples. Uniform signed cancellation remains open. [EnergyDoubling](EnergyDoubling.lean), [ClockHalf](ClockHalf.lean).

## Reproduction

Use Lean and Mathlib 4.35.0 with the Mathlib build directories in LEAN_PATH. Work in a fresh directory. Copy all the .lean files here and replay74.sh into it, plus the following existing modules from the same source revision.

- [../dyadic-thinning](../dyadic-thinning/) — WindCap.lean, ClockCore.lean, Dyadic.lean, Thinning.lean, Charge.lean, Signed.lean, Partners.lean
- [../pen-gauss](../pen-gauss/) — FourierHelix.lean
- [../signed-orders](../signed-orders/) — Wheel57.lean, Order58.lean, Mean58.lean, Band58.lean, Same58.lean, Threshold58.lean, Family58.lean, Wilson59.lean

Run `bash replay74.sh` in that directory. It compiles four independent sequences, runs leanchecker, and emits the direct references and axiom audit in [Refs74.log](Refs74.log). The 153 public declarations are listed in [Refs74.lean](Refs74.lean). Internal helpers and previously published imports are not counted again. The earlier single-anchor calculation has its own ShellSeed namespace to avoid conflicts with the weighted version. The two D61 checks are independent source modules with distinct namespaces. SHA256SUMS covers the distributed sources, script, guide and logs before replay.
