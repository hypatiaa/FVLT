# Rule 30 dependency pins

Use the lock beside the sources in this checkout. The [manifest](dependencies.json) records direct imports and SHA-256 hashes of the FVLT and upstream Lean sources in each group, with CRLF converted to LF. Paths start at FVLT’s Lean directory or the upstream kit root. Counts refer to modules per group. The groups overlap.

| FVLT group | FVLT | Upstream | Wolfram Institute Rule30PrizeKit |
|---|---:|---:|---|
| [theorems](../theorems) | 87 | 19 | [5fb5915](https://github.com/WolframInstitute/Rule30PrizeKit/tree/5fb591588cfa869bfdc47946799b5ddd70a903d1) |
| [kernel-port](../projects/kernel-port) | 64 | 16 | [7d66504](https://github.com/WolframInstitute/Rule30PrizeKit/tree/7d665044b904117af9e82328aeb90a30692b2b85) |
| [rule30-cube](../projects/rule30-cube) | 4 | 37 | [abd14ea](https://github.com/WolframInstitute/Rule30PrizeKit/tree/abd14eaf1d4ed7f76f40f3b4df3d4e99aa1969ca) |
| [garden-of-mathematics](../projects/garden-of-mathematics) | 6 | 0 | No kit dependency |

The theorem collection uses [Rule30Realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Realization.lean) and [Rule30FiniteConfigs](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean). FVLT supplies [Rule30LeftConductorTransferV1](../theorems/Ruliology/CellularAutomata/Rule30LeftConductorTransferV1.lean) under the same namespace. The kernel project preserves its [16 historical kit hashes](../projects/kernel-port/replay/kit_deps.txt). Keep the roots separate.

## Reproduce from the FVLT repository root

Use Python 3.10 or newer and Lean 4.35.0 with its matching leanchecker on PATH. The following Bash commands fetch the three pinned kit archives into a fresh directory and compare the planned imports and hashes against the lock. Run the commands in one session.

```bash
set -euo pipefail
kits=$(mktemp -d)
for rev in 5fb591588cfa869bfdc47946799b5ddd70a903d1 7d665044b904117af9e82328aeb90a30692b2b85 abd14eaf1d4ed7f76f40f3b4df3d4e99aa1969ca
do
  dir="$kits/${rev:0:4}"
  mkdir "$dir"
  curl -fsSL "https://codeload.github.com/WolframInstitute/Rule30PrizeKit/tar.gz/$rev" | tar -xz -C "$dir" --strip-components=1
done
python3 Lean/rule30-lock/replay.py "$kits" --check
```

For compilation, provide a Lake packages directory with an already built [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) checkout named `mathlib` and its dependencies as sibling checkouts at the revisions in [its manifest](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/lake-manifest.json). This is where `Mathlib.Tactic` comes from. Use clean builds from those revisions. The script checks Git HEAD and tracked edits, and trusts the installed toolchain and built package artifacts.

```bash
python3 Lean/rule30-lock/replay.py "$kits" /path/to/.lake/packages
```

Append one or more group names from the table to limit compilation. Each group gets its own temporary directory. The script compiles by import order and runs `leanchecker -v` on the group. A PASS line belongs only to that group. The replay sets LEAN_NUM_THREADS=2 to limit concurrent checker tasks and peak memory use. Large kernel certificates can take time.

## Scope

The lock covers Rule 30 work in this public Lean tree. It includes supporting modules and reverse dependencies selected by [the replay script](replay.py). The script reads the single-module import lines used here. Review the selection again if adding new project roots, changing import syntax or regenerating the lock. The maintainer option `--generate` replaces the manifest and skips verification.

Replaying a module checks its declarations under their stated assumptions. It does not validate a viewer’s rendering or settle the Rule 30 prize questions.
