# FVLT Fourier 0.29.0 · 50 tools

[Open the Combined Fourier Instrument](https://hypatiaa.github.io/FVLT/viewers_latest/combined-oracle.html#phasor) and select ζ & Ramanujan.

- Tool 50 adds phasor for finite Dirichlet chains, Ramanujan sums, complementary pairs modulo 12 and numerical zeta estimates.
- Use coherent for exact rational energy and its first-term lower bound.
- Both operations return viewer replay settings. The preceding 49 tool schemas stay unchanged.
- The [Lean identities](https://github.com/hypatiaa/FVLT/blob/fvlt-fourier-v0.29.0/Lean/projects/fourier-pen-energy/PhasorBridge.lean) concern finite sums. Uniform signed cancellation remains open.

# FVLT Fourier v0.28.0 · 50 tools

The MCP and Hermes downloads share the same 50 tools and preserve all 48 previous tool schemas except the expanded JEPA interface.

- [CombinedFourierInstrument](COMBINED.md) compares three Fourier pens in the plane, on a Clifford torus and on the Hopf sphere. It reports complex sums, interference and exact certificates for supported settings.
- [OrbitGuard](ORBIT_GUARD.md) checks whether one rotation can align signed frequencies and evaluates finite occupation constraints.
- [JEPA](TYPED.md) adds typed constraints, history-based prediction and separate evidence checks. Finish ongoing trials with their original version.

Run `python -B check_install.py` after installing requirements. The Hermes edition adds its skill and configuration example. Keep private ledgers outside the extracted folder.

## Previous release v0.27.0

Both archives contain 48 MCP tools. See [signed arithmetic and proof budgets](SIGNED_TOOLS.md) for examples.

- MultiscaleSignedEnergy evaluates exact signed dyadic and WindCap clock energies.
- ArithmeticInteractionSpectrum resolves packet energy and cross terms by group.
- ProofBudget tracks named dependencies, declared equivalences and uniformity. Only target ancestry is audited. Evidence references are supplied by callers.

The uniform estimate remains open. Run python -B test_candidate.py for the new stdio checks.

## Previous release v0.26.0

Adds [Rule30TernaryPen](RULE30.md) with 325 bounded scan selections and eleven finite completion checks.

## Previous release v0.25.4

- Comparator validates missing or stale receipts without exposing local paths, classifies invalid arguments and supplies structured results to modern MCP clients. FVLT_COMPARATOR_DIR redirects private receipts.
- JEPA and Comparator align structured reading limits and normalize map keys. The inline proof grammar stays restricted. See [JEPA.md](JEPA.md).
- The optional Linux SageBatch server reports its capabilities and handles invalid or oversized input without ending the session. See [SAGE_BATCH.md](SAGE_BATCH.md).
- Run python -B check_install.py after extraction to check the core server with temporary data.

## Earlier changes

Fixes JEPA absolute-error scoring in Lean output, configurable trial storage and optional predictor isolation, PairedFourier errors and phase documentation, client configuration and tool metadata. Use FVLT_JEPA_ISOLATED=1 for the predictor and a separate curator process for masking and reveal. Use FVLT_JEPA_DB to select a private writable ledger. Targets remain readable to users with file access. Finish open trials on their original version before switching.

Both editions include PairedFourier, KnotPhase and JEPA. See [JEPA.md](JEPA.md) for a worked trial. Use a private writable parent folder. JEPA saves targets in clear text in jepa-v1.sqlite3 beside the installation folder. Keep it private. See [LICENSE.txt](LICENSE.txt) and [NOTICE.txt](NOTICE.txt).

## Previous release v0.23.0

This release adds VernierCrossSpectrum, CrystalClip, MinimumRouting, StageReplay, FormulaAudit, and DagExport to the 34-tool v0.22.1 catalog. The two archives share the same server. Each includes 41 Stage modules, two Lean audit sources, and the compiled dependency graph covering 419 audited theorems. The sanitized receipt preserves the original baseline digest and Lean and Mathlib identifiers. Verification checks the bundled evidence offline. A fresh kernel replay requires a separately configured runner.

The row solver assumes unrestricted opposite-sign partners across adjacent prime rows. Finite experiments leave uniform signed cancellation open. The distributions focus on MCP. Browser viewers, private deployment scripts, and raw replay logs are excluded.
