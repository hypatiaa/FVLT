# Independent replay of Ergo's prime hierarchy extension

**PASS on Scout, December 13, 2026, 18:47:55–18:49:31 UTC.** All 22 source modules compiled from the copied Lean files with automatic implicit arguments disabled and warnings treated as errors. Each passed a separate standard Lean kernel replay through `leanchecker -v`. The 163 distinct audited declarations comprise 106 original and 57 extension results. None required axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

[Fresh output](audit/fresh.log) · [Ergo's prior output](audit/extension-verify.log) · [Independent comparison](CHECK.txt) · [Environment](audit/environment.txt) · [Original hashes](audit/before.sha256) · [After hashes](audit/after.sha256)

## Scope

The [extension record](audit/EXTENSION.md) matches this baseline. The [power graph](audit/FVLT/PowerGraph.lean) and [bit reduction](audit/FVLT/BitArithmeticClosed.lean) provide arithmetic formulas for powers of two and Ackermann membership. The [ordinal code](audit/FVLT/OrdinalCodes.lean) satisfies the membership/order equivalence. The [ordinal graph](audit/FVLT/OrdinalGraph.lean) gives a formula of arithmetic for the input conversion from an ordinary integer to its ordinal code. The fresh [extension axiom reports](audit/audit-extension-flat.log) include these declarations.

The baseline does not implement arithmetic as formulas of pure membership on ordinal codes, bidirectional satisfaction transfer, or the stage equality. In particular [ConstructibleInitial.lean](audit/FVLT/ConstructibleInitial.lean) defines `SetFormula.definableSets` by evaluating on the constant raw input `n`. An ordinal-input family needs explicit input conversion. This verification is independent of any subsequent additions.

## Isolation and comparison

Scout's source directory was `/home/saphir/prime-hierarchy-extension-20261213`. Neither it nor the Lean environment wrapper was a Git checkout. No project AGENTS.md, Probe.lean, or symlinks were found in that source snapshot. All 43 regular files, including untracked and prebuilt files, were copied with their original bytes. The [before](audit/before.sha256), [copy](audit/snapshot.sha256), [copy after verification](audit/snapshot-post.sha256), and [original after verification](audit/after.sha256) SHA-256 inventories agree. The original 22-file manifest also passed. The local evidence folder includes all project sources, audit scripts, and the documents needed for the manifest.

The [runner](replay.sh) invoked the [unaltered verification script](audit/verify_extension.sh) with one Lean thread and reduced scheduling priority. Its private output directory was `/tmp/discipline-hf-independent.6NxPq4qb/build/tmp.vqxk1RMu0l`. The copied prebuilt FVLT objects were outside LEAN_PATH. Existing third-party dependency builds were reused read-only. Lean 4.34.1 commit `5045d0056413266e57c625dcd7c365b10e377c52` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` matched the handoff. All dependency HEADs matched the [manifest](audit/lake-manifest.json). This was a project recompilation and kernel replay against those dependencies. It did not rebuild Mathlib from source.

The full receipt matches Ergo's after replacing the temporary build path. The fresh log SHA-256 is `a53b87877a9ae431cf89cab03e25c66877ef58ad42871077e3ac639cf5cf15c5`. A supplementary scan of the module and audit sources found no placeholders or new axiom declarations. The [offline checker](check.py) compared declaration names as multisets after the initial implementation identified a Linux locale versus Python sort-order difference. All names and counts agree.

## Published replay subset

Run python -B check.py offline for the distributed sources, recorded checks, environment, and axioms. The historical manifests and CHECK.txt describe the original snapshot. This release omits the project's two paper files, literature note, and original README. The published checker skips only these four files. Use [verify_hf.sh](../SCOUT_ORDINAL_ARITH_20261213/verify_hf.sh) as described in the [package notes](../README.md). Original verification scripts which require the full snapshot are preserved for reference.
