#!/usr/bin/env python3
"""
Generate REPORT.md and SHA256SUMS.txt for PRIME_CONVOLUTION_STAGE2_20261207
strictly from saved evidence.json, SCOUT_LEAN_REPLAY.log, and files on disk.

Prepared by Vision seat (antigravity:vision) for saphir.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re


def sha256_file(path: pathlib.Path) -> tuple[int, str]:
    data = path.read_bytes()
    return len(data), hashlib.sha256(data).hexdigest()


def parse_replay_log(log_text: str) -> dict:
    lines = [line.rstrip() for line in log_text.splitlines()]
    lean_version = next((l for l in lines if l.startswith("Lean (version ")), "unknown")
    mathlib_commit = next((l.split()[1] for l in lines if l.startswith("Mathlib ")), "unknown")
    lean_sha = next((l.split()[0] for l in lines if l.endswith("  PrimeConvolutionStage2.lean")), "unknown")
    leanchecker_pass = any(l == "leanchecker PASS PrimeConvolutionStage2" for l in lines)

    axioms: dict[str, str] = {}
    cur_decl = None
    cur_buf: list[str] = []
    for line in lines:
        m = re.match(r"^'([^']+)' depends on axioms: \[(.*)$", line)
        if m:
            cur_decl = m.group(1)
            rest = m.group(2)
            if rest.endswith("]"):
                axioms[cur_decl] = "[" + rest
                cur_decl = None
            else:
                cur_buf = [rest]
        elif cur_decl is not None:
            cur_buf.append(line.strip())
            if line.strip().endswith("]"):
                axioms[cur_decl] = "[" + " ".join(cur_buf)
                cur_decl = None
                cur_buf = []

    return {
        "lean_version": lean_version,
        "mathlib_commit": mathlib_commit,
        "lean_sha": lean_sha,
        "leanchecker_pass": leanchecker_pass,
        "axioms": axioms,
        "raw_lines": lines,
    }


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent
    evidence = json.loads((root / "evidence.json").read_text(encoding="utf-8"))
    replay_text = (root / "SCOUT_LEAN_REPLAY.log").read_text(encoding="utf-8")
    replay = parse_replay_log(replay_text)

    if not replay["leanchecker_pass"]:
        raise RuntimeError("SCOUT_LEAN_REPLAY.log does not contain leanchecker PASS PrimeConvolutionStage2")
    for decl, ax in replay["axioms"].items():
        if "sorryAx" in ax:
            raise RuntimeError(f"Declaration {decl} depends on sorryAx: {ax}")

    tracked = [
        "PrimeConvolutionStage2.lean",
        "replay_scout.sh",
        "SCOUT_LEAN_REPLAY.log",
        "cofactor_probe.py",
        "evidence.json",
        "generate_report.py",
    ]
    file_meta: dict[str, tuple[int, str]] = {}
    for name in tracked:
        file_meta[name] = sha256_file(root / name)

    lines: list[str] = []
    lines.append("# Prime Convolution Stage 2 Report (`PRIME_CONVOLUTION_STAGE2_20261207`)")
    lines.append("")
    lines.append("- **Prepared by:** Vision seat (`antigravity:vision`) for `saphir`")
    lines.append("- **Pinned predecessor brief:** `WILSON_PRINCIPAL_VARIANT_20261207/ROUTE.md` §3 (*The independent cancellation gap*) and `PS_SURPLUS_BOUND_20261207/EndpointSurplusBound.lean` (`BandCancellation` criterion)")
    lines.append(f"- **Lean toolchain (Scout self-check):** `{replay['lean_version']}` (`-DwarningAsError=true`)")
    lines.append(f"- **Mathlib commit:** `{replay['mathlib_commit']}`")
    lines.append(f"- **`leanchecker` status:** `PASS` (`leanchecker PASS PrimeConvolutionStage2`)")
    lines.append("")
    lines.append("## 1. Formalized Theorems (`PrimeConvolutionStage2.lean`)")
    lines.append("")
    lines.append("| Theorem | Statement Summary | Axioms Reported |")
    lines.append("|---|---|---|")
    summaries = {
        "PrimeConvolutionStage2.moebius_mul_vonMangoldt_eq_neg_mul_log": "`∑_{(d,m) ∈ divisorsAntidiagonal n} μ(d) Λ(m) = -μ(n) log n`",
        "PrimeConvolutionStage2.logBandSum_eq_neg_signedCofactorSum": "`logBandSum X = -signedCofactorSum X` (`∑_{X/2 < n ≤ X, (n,6)=1} μ(n) log n = -∑_{1 ≤ d ≤ X, (d,6)=1} μ(d) (ψ₆(X/d) - ψ₆(X/(2d)))`)",
        "PrimeConvolutionStage2.signedCofactorCancellation_iff_bandCancellation": "`SignedCofactorCancellation ↔ BandCancellation` (Abel partial summation equivalence)",
        "PrimeConvolutionStage2.termwise_sqrt_cofactor_sum_ge_linear": "`(X : ℝ) / 12 ≤ ∑_{1 ≤ d ≤ X} |bandTerm d| · √(X / d)` for every `X ≥ 1`",
    }
    for decl, ax in replay["axioms"].items():
        desc = summaries.get(decl, decl)
        lines.append(f"| `{decl}` | {desc} | `{ax}` |")
    lines.append("")
    lines.append("## 2. Mathematical Meaning for Stage 2 (`ROUTE.md` §3)")
    lines.append("")
    lines.append("1. **Exact algebraic transfer is lossless (`SignedCofactorCancellation ↔ BandCancellation`):** Passing between the coprime-to-6 dyadic Möbius band `V(X)` (`BandCancellation`) and the signed prime-cofactor sum `signedCofactorSum X` incurs at most logarithmic Abel summation factors absorbed cleanly into `X^{1/2 + ε}` for every `ε > 0`.")
    lines.append("2. **Why termwise two-sided square-root error fails (`≥ X / 12`):** Replacing each prime-cofactor difference `ψ₆(X/d) - ψ₆(X/(2d))` with a termwise `O(√(X/d))` bound sums to at least `(X : ℝ) / 12` across squarefree `(d, 6) = 1` cofactors, strictly linear in `X` rather than `X^{1/2 + ε}`.")
    lines.append("")
    lines.append("## 3. Multi-Scale Empirical Probe (`cofactor_probe.py` -> `evidence.json`)")
    lines.append("")
    lines.append(f"- **Max scale:** `X = {evidence['max_X']:,}` (`{evidence['prime_count_up_to_max_X']:,}` primes sieved in `{evidence['sieve_build_sec']}`s; total `{evidence['total_sec']}`s)")
    lines.append("- Note: `E₆(Y) := ψ₆(Y) - Y`; `realized_E6_abs_sum := ∑_{1 ≤ d ≤ X, (d,6)=1} |μ(d)| · |E₆(X/d) - E₆(X/(2d))|`.")
    lines.append("")
    lines.append("| `X` | `bandSum(X)` | `|logBandSum + signedCofactorSum|` | `|S| / (√X log X)` | `termwiseSqrt / X` (thm `≥ 1/12 = 0.0833`) | `realizedE6Abs / X` |")
    lines.append("|---:|---:|---:|---:|---:|---:|")
    for r in evidence["scales"]:
        lines.append(
            f"| `{r['X']:,}` | `{r['band_sum']}` | `{r['identity_abs_diff']:.3e}` | "
            f"`{r['signed_cofactor_over_sqrt_X_log_X']:.6f}` | `{r['termwise_sqrt_over_X']:.6f}` | "
            f"`{r['realized_E6_abs_over_X']:.6f}` |"
        )
    lines.append("")
    lines.append("## 4. Self-Check Artifacts & SHA-256 Manifest")
    lines.append("")
    lines.append("| File | Bytes | SHA-256 |")
    lines.append("|---|---:|---|")
    for name in tracked:
        size, digest = file_meta[name]
        lines.append(f"| `{name}` | `{size}` | `{digest}` |")
    lines.append("")

    report_path = root / "REPORT.md"
    report_path.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    r_size, r_sha = sha256_file(report_path)

    sums_lines = [f"{file_meta[n][1]}  {n}" for n in tracked]
    sums_lines.append(f"{r_sha}  REPORT.md")
    sums_path = root / "SHA256SUMS.txt"
    sums_path.write_text("\n".join(sums_lines) + "\n", encoding="utf-8", newline="\n")

    # Verify all hashes on disk against SHA256SUMS.txt
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        expected_sha, fname = line.split("  ", 1)
        _, actual_sha = sha256_file(root / fname)
        if expected_sha != actual_sha:
            raise AssertionError(f"Checksum mismatch for {fname}: {expected_sha} != {actual_sha}")

    print(f"Generated {report_path} ({r_size} bytes, sha256={r_sha})")
    print(f"Verified SHA256SUMS.txt ({len(sums_lines)} entries, all OK)")


if __name__ == "__main__":
    main()
