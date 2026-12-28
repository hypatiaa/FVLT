[Typed signed trials](TYPED.md)

# FVLT Fourier 0.28.0 · Definition fidelity

## Research challenges in 0.28.0

Comparator lists 17 challenges. Run show with cubicIngham for the conditional convolution limit, or cubicCoordinates for the coordinate implication under an assumed limit. Both expose a structured M1:: contract. Compare an independently written reading at fidelity, then pass that reading and fidelity_receipt to freeze. Check with challenge, digest, frozen_receipt and proof tactics. For example, on cubicCoordinates only, try `exact fromComplex253 conv253 (wave253 r γ) limit`. A successful frontier check requires kernel replay. An unresolved result records a failed submission. A separate [Lean proof of the analytic bridge](https://github.com/hypatiaa/FVLT/tree/597cef81cddbcfc576bb6618d1a2a581b8bbab4e/Lean/projects/dyadic-thinning/ledger/Cert31/PriorityA) discharges the implication under the locked hypotheses. The bundled challenge metadata records the original scope. The concrete arithmetic and numerical hypotheses still require verification.

## Comparator proof and storage limits

The inline checker accepts a restricted proof script of at most 32 lines and 1,800 characters. The allowed line starters are `rfl simp grind omega decide trivial assumption contradiction constructor intro cases exact apply rw`. Their arguments allow ASCII letters and digits, underscore, spaces, dots, commas, parentheses, square brackets, γ, δ, ε and ₁. Other characters, forbidden terms and new imports are rejected. Even a valid Lean proof may need separate offline checking. For longer proofs, build the supporting modules with Lean, compare the statement to the frozen declaration, run leanchecker and record that result separately. A receipt from this interface covers only the checked submission.

Receipts default to `~/.fvlt-comparator`. Set `FVLT_COMPARATOR_DIR` to a private writable directory for both freeze and check. A missing, unreadable or stale freeze fails without returning the path. Keep active trials on their original version because the definition checker and structured comparison hashes bind receipts to the implementation. Modern MCP sessions (2025-06-18 and later) also receive Comparator results in `structuredContent`.

Each declaration or reading has a 2,000-character limit, counting the `M1::` prefix and whitespace. Parameter names in normalization and exponent maps use NFC and trimmed whitespace. Collisions after normalization are invalid.

In a trusted built Mathlib project using Lean 4.35.0 via elan, run `lake env python -B /path/to/prepare_frontier.py` once before frontier freeze or check. This compiles and replays two modules and creates local runtime files under targets. Never redistribute that directory after setup. Rebuild after moving the project. Use `python -B test_frontier.py` to test all listings and both proof outcomes. The two .example files can be copied as .lean files for optional scaling and equivalence proofs.

For JEPA use challenge=cubicIngham at mask with discovery=true, visible and baseline. Use the structured reading at predict, fidelity and freeze. M1:: compares ordered quantifiers, exact rational parameters, domains, goals and declared dependencies. Reordered sets and equivalent fractions are accepted. This does not establish semantic equivalence or catch undisclosed assumptions. The numeric probe design belongs in visible. Evidence hashes remain caller-supplied.

[SageBatch](SAGE_BATCH.md) is a separate optional stdio server for trusted Linux users. Launch sage_batch.py with a Sage-enabled Python and -B. It accepts Python code, precision (default 200 bits) and timeConstraint (default 60 seconds). It provides CBF and RBF, retains no interactive session and writes private job artifacts and SHA-256 receipts under ~/.fvlt-sage/batch-results. Code runs with full user privileges. Never expose this server to untrusted callers. It is separate from the 48-tool default catalog.


Before freezing, run fidelity on JEPA or Comparator. Declare the intended definition at mask and the reading at predict. For WindCap.supp/v1 submit the actual probe_row for x = 62 and d = 7. Preserve failures. A matching declaration alone does not establish mathematical equivalence. Use the returned fidelity_receipt at freeze and retain the resulting commitment or frozen_receipt for reveal or check. Comparator requires Lean 4.35.0 installed through elan. Finish ongoing work in its original process and version.

For a built-in trial mask with cutoffs [1418], observe, then predict with method and assumptions plus reading = KnotPhase.positive_excess/v1. Use the same reading for fidelity and freeze. Supply the freeze receipt as commitment to reveal, then call score and audit. For isolated prediction set FVLT_JEPA_ISOLATED=1 only in the predictor process. Keep the database private.

## The divisor cutoff


[WindCap.supp](https://github.com/hypatiaa/FVLT/blob/9b6b15a81d6cc0e794ab091bf364051c86df9265/Lean/projects/dyadic-thinning/WindCap.lean#L148-L150) recomputes the row at each input x. Even when x is a divisor of a larger atom, e ranges over the full interval. Let h = floor(sqrt(3x)). Both d and e must be squarefree and coprime to 6, with 1 ≤ d < e ≤ h and de > h. At x = 62 and d = 7 the row is [11,13]. Adding e ∣ x removes both.

[Lean witness](WindCapProbe.lean) · [Kernel replay and tests](WindCapProbe.log) · [Regression script](test_fidelity.py)

The Lean witness imports the actual definition. It proves membership and exclusion for these two entries. The separate cutoff62 comparator checks the complete finite list using a small Init implementation. Only the first witness was independently replayed with leanchecker.

## MCP calls

1. For JEPA mask supply definition = WindCap.supp/v1 plus the ordinary visible, target and baseline fields. At predict supply reading = WindCap.supp/v1, probe_row computed by the candidate at x = 62 and d = 7, method, assumptions and predicted values. An alternative reading is WindCap.supp/divisor-only. A failed prediction's declaration stays fixed. Start a new trial to correct it.
2. Call JEPA fidelity with trial and the same reading. Inspect match, probe_matches, scope and differences. On success call freeze with trial, reading and fidelity_receipt set to the returned receipt. Use the new freeze receipt for reveal. The audit retains the definition report.
3. For Comparator show challenge cutoff62. Call fidelity with challenge, reading and probe_row, then freeze with those inputs and fidelity_receipt. Supply challenge, digest, frozen_receipt from freeze and proof = decide at check. A digest from show alone cannot authorize check.
4. Other comparator targets use the exact definition identifier from show after reviewing the Lean text. Generic JEPA trials use the curator's exact clause and a separately declared reading. Built-in cutoffs use KnotPhase.positive_excess/v1. These paths check declaration agreement only.

## Scope and reproducibility

Run python -B test_fidelity.py on a Linux host with Lean 4.35.0 installed via elan. The script uses temporary receipts and an isolated SQLite ledger. For Lean put the compiled WindCap module and matching Mathlib dependencies on LEAN_PATH, compile lean -o WindCapProbe.olean WindCapProbe.lean and run leanchecker WindCapProbe with the current directory on LEAN_PATH.

The seven support comparisons use two implementations. A submitted row can be copied or mislabeled. Agreement does not establish arbitrary code equivalence, model intent, signed weights, or uniform cancellation. Hashes bind inputs and detect changes in a trusted installation. They are not authentication. For genuine unknowns this release does not add external target ingestion. Never score a placeholder.

The idea of testing altered definitions is discussed in [David Jordan's account of the golden library](https://www.anthropic.com/research/tools-for-a-golden-library). The cutoff example and implementation here are FVLT's.

## Discovery in 0.28.0
Use discovery=true at mask with a declared definition, visible description and a genuine baseline. Omit target. Predict and pass fidelity as usual. At reveal supply the freeze commitment, measured target vector, evidence_source and evidence_sha256 of the underlying file. This records a caller assertion. Independently check the file and derivation. An unknown result is never a vector of zeros. Only upper bounds report violations. Underestimates and overestimates describe direction for both metrics. Comparator proof_scope covers the displayed statement only.
