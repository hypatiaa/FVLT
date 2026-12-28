---
name: fvlt-fourier
description: Explore exact Fourier energy, divisor lattices, finite cancellation, and Lean Stage evidence with the FVLT Fourier MCP tools.
---

Use tool_search with a name from catalog.json, then tool_describe and tool_call using the discovered name. Inspect the schema first. Report parameters, denominators, and exact values.

- CombinedFourierInstrument with {"Q":6,"t2":5,"s":0.5,"weightMode":"mobius"} gives an exact defect of -4 sqrt(3). Report numerical coordinates separately from exact certificates.
- OrbitGuard checks alignment and finite occupation. Read ORBIT_GUARD.md for its scope.
- JEPA signed-v2.2 accepts typed contracts. Follow TYPED.md and keep ledgers private. Distinguish digest checks, arithmetic replay and blinding.
- MultiscaleSignedEnergy with {"operation":"windcap","x":62,"row":7,"detail":true} returns slow endpoints. Bill the full clock n.
- ArithmeticInteractionSpectrum accepts those records with groupBy ["rank","exchange"]. Use vernier mode only with complete conductor blocks.
- ProofBudget checks declared costs and dependencies. Inspect standing, cycles, equivalenceCycles and missing evidence. It cannot verify a proof. See SIGNED_TOOLS.md.
- Rule30TernaryPen with {} returns the even-age square. Use {"operation":"completions"} to replay finite parity forecasts. No recurrence proof follows.
- VernierCrossSpectrum with {"x":1418,"w":2} gives R_w = 2756. Distinguish full conductor energy from Ramanujan-line energy.
- CrystalClip with {"primes":[5,7,11,101]} gives eta = 53/4896.
- MinimumRouting with {"policy":"fixed"} gives 5912 reopenings at the supplied row capacities. Free routing allows survivor locations to change.
- StageReplay with {"operation":"verify"} checks saved evidence offline. DagExport with {"operation":"lookup","name":"stageIdentification"} follows dependent-to-prerequisite edges.
- FormulaAudit with {"operation":"controls"} checks constructor handling. Generated Lean needs compilation. Ask before writing a regression or invoking an external runner.
- For the complete set, use the server's tools/list. Keep finite results distinct from uniform bounds and disclose any missing optional backend.

Use PairedFourier for paired lifts (positive-angle `exp(+2*pi*i*t)` phasors) and KnotPhase for signed row predictions. For JEPA, mask a target, observe, predict, check fidelity, freeze and save the receipt before revealing (`audit` withholds the freeze receipt until reveal). Set `FVLT_JEPA_DB` for an explicit private ledger path, and set `FVLT_JEPA_ISOLATED=1` on predictor sessions to disable in-band `JEPA` `mask`/`reveal` and `KnotPhase` `reveal` calls (process-level isolation only, not filesystem isolation). Score and audit on the same host. Check formalize output in Lean before claiming a proof. Keep the trial ledger private.

Before freezing, run fidelity on JEPA or Comparator. Declare the intended definition at mask and the reading at predict. For WindCap.supp/v1 submit the actual probe_row for x = 62 and d = 7. Preserve failures. A matching declaration alone does not establish mathematical equivalence. Use the returned fidelity_receipt at freeze and retain the resulting commitment or frozen_receipt for reveal or check. Comparator requires Lean 4.35.0 installed through elan. Finish ongoing work in its original process and version.

For cubicIngham and cubicCoordinates read the package JEPA.md. Keep the conditional coordinate proof separate from the analytic implication and its remaining arithmetic inputs.

Tool 50 also accepts {"operation":"phasor","Q":12} for numerical chains or {"operation":"coherent","X":100,"B":6} for exact rational energy. See COMBINED.md.
