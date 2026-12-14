"""Check a proof walkthrough against its replay-backed Proof IR.

The pass verdict is reserved for the canonical output. Citation and spelling
checks on edited prose can flag errors, but cannot verify its claims.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from typing import Any


STEP_CITE_RE = re.compile(r"\[?(S\d+(?:\.\d+)*)\]?")
BRACKET_STEP_RE = re.compile(r"\[(S\d+(?:\.\d+)*)\]")
BACKTICK_SPAN_RE = re.compile(r"`([^`]+)`")
DOTTED_IDENT_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)+\b")
WORD_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*\b")

TACTIC_AND_AXIOM_TOKENS = frozenset(
    {
        "sorry",
        "sorryAx",
        "axiom",
        "admit",
        "simp",
        "omega",
        "linarith",
        "ring",
        "decide",
        "aesop",
        "tauto",
        "rfl",
        "exact",
        "apply",
        "rw",
        "induction",
        "cases",
    }
)

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def canonical_exposition(theorem: dict[str, Any]) -> str:
    """Render the fixed statements and step quotations without adding claims."""
    rows = [f"## `{theorem['name']}`", "", "**Lean binders in order**"]
    for binder in theorem["binders"]:
        rows.append(f"- `{binder['name']} : {binder['type']}` ({binder['binder']})")
    if not theorem["binders"]:
        rows.append("None.")
    rows.extend(["", f"**Conclusion**  `{theorem['conclusion']}`",
                 "", "**Generated Proof IR steps**"])
    rows.extend(f"- [{step['step_id']}] {step['summary']}" for step in theorem["steps"])
    audit = theorem.get("kernel_receipt")
    axioms = sorted(audit["transitiveAxioms"]) if audit is not None else []
    audit_text = ", ".join(f"`{axiom}`" for axiom in axioms) or "none"
    if audit is None:
        audit_text = "kernel audit unavailable"
    rows.extend(["", f"**Transitive axioms**  {audit_text}"])
    return "\n".join(rows)


def audit_exposition(
    pack: dict[str, Any],
    exposition_text: str,
    theorem_name: str | None = None,
) -> dict[str, Any]:
    if pack.get("format") not in {"lean-vector-llm-pack/0.2", "lean-vector-llm-pack/0.2.2"}:
        raise ValueError(f"Unsupported LLM pack format: {pack.get('format')}")
    theorems = pack.get("theorems", [])
    if not theorems:
        raise ValueError("LLM pack contains no theorems")

    if theorem_name is None:
        if len(theorems) != 1:
            raise ValueError("Multiple theorems in LLM pack; pass --theorem NAME")
        thm = theorems[0]
    else:
        matches = [t for t in theorems if t["name"] == theorem_name]
        if not matches:
            raise ValueError(f"Theorem {theorem_name!r} not found in LLM pack")
        thm = matches[0]

    step_ids = {s["step_id"] for s in thm.get("steps", [])}
    allowed_symbols = set(thm.get("allowed_symbols", []))
    binder_names = {p["name"] for p in thm.get("parameters", [])} | {
        h["name"] for h in thm.get("hypotheses", [])
    }
    safe_prose_words = {
        "Prop",
        "Type",
        "Sort",
        "Nat",
        "succ",
        "let",
        "have",
        "fun",
        "forall",
        "exists",
        "ih",
        "this",
        "x_1",
        "n_1",
        "m_1",
    }

    cited_steps = BRACKET_STEP_RE.findall(exposition_text)
    unknown_step_citations = sorted({sid for sid in cited_steps if sid not in step_ids})
    canonical = (pack.get("format") == "lean-vector-llm-pack/0.2.2" and
                 exposition_text.strip() == canonical_exposition(thm))

    hallucinated_symbols: list[str] = []
    seen_bad: set[str] = set()
    spans = [] if canonical else BACKTICK_SPAN_RE.findall(exposition_text)
    for span in spans:
        s = span.strip()
        if not s:
            continue
        # Skip pure step citations `[S1]` / `S1.2`
        if STEP_CITE_RE.fullmatch(s):
            continue
        # Strip `[S1]` if embedded
        cleaned = BRACKET_STEP_RE.sub("", s)
        # Strip binder subscripts / numbers like ih.1 or Foo.bar
        for dotted in DOTTED_IDENT_RE.findall(cleaned):
            # Ignore numeric tuple projections on binders like `ih.1`
            base, tail = dotted.split(".", 1)
            if tail.isdigit() and (base in binder_names or base in safe_prose_words):
                continue
            if dotted not in allowed_symbols and dotted not in seen_bad:
                seen_bad.add(dotted)
                hallucinated_symbols.append(dotted)

        # Also check standalone Lean/tactic keywords inside backticks if used alone
        if s in TACTIC_AND_AXIOM_TOKENS and s not in allowed_symbols:
            if s not in seen_bad:
                seen_bad.add(s)
                hallucinated_symbols.append(s)
        elif WORD_RE.fullmatch(s):
            if (
                s[0].isupper()
                and s not in allowed_symbols
                and s not in binder_names
                and s not in safe_prose_words
                and s not in seen_bad
            ):
                seen_bad.add(s)
                hallucinated_symbols.append(s)

    audit = thm.get("kernel_receipt")
    checked = bool(audit and audit.get("kernelRechecked") is True)
    transitive = set(audit["transitiveAxioms"]) if audit else set()
    flags = set(thm.get("axioms_or_sorry_flags", [])) | transitive
    sorry_flagged = "sorryAx" in flags

    violations: list[str] = []
    if unknown_step_citations:
        violations.append(f"Unknown step citations: {', '.join(unknown_step_citations)}")
    if hallucinated_symbols:
        violations.append(f"Unallowed symbols not in Proof IR: {', '.join(hallucinated_symbols)}")
    if not cited_steps:
        violations.append("Exposition contains zero `[S...]` step citations")
    if sorry_flagged:
        violations.append("The theorem depends on `sorryAx`. It cannot receive GROUNDED_PASS.")

    review_reasons = []
    if not canonical:
        review_reasons.append("Edited or free-form exposition requires semantic review.")
    if not checked:
        review_reasons.append("No theorem replay is attached to the Proof IR.")
    if transitive - STANDARD_AXIOMS:
        review_reasons.append("Review the theorem's nonstandard transitive axioms.")
    if violations:
        verdict = "GROUNDING_VIOLATION"
    elif review_reasons:
        verdict = "REVIEW_REQUIRED"
    else:
        verdict = "GROUNDED_PASS"
    covered = sorted(set(cited_steps) & step_ids)
    return {
        "format": "lean-vector-grounding-audit/0.2.2",
        "theorem": thm["name"],
        "verdict": verdict,
        "step_count": len(step_ids),
        "cited_valid_steps": covered,
        "step_coverage_ratio": round(len(covered) / len(step_ids), 4) if step_ids else 1.0,
        "unknown_step_citations": unknown_step_citations,
        "hallucinated_symbols": hallucinated_symbols,
        "sorry_flagged": sorry_flagged,
        "kernel_rechecked": checked,
        "canonical_match": canonical,
        "review_reasons": review_reasons,
        "violations": violations,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Check whether a proof walkthrough matches its replay-backed Proof IR."
    )
    parser.add_argument("llm_pack", help="Path to lean-vector-llm-pack/0.2 JSON file")
    parser.add_argument("exposition", help="Path to Markdown or text exposition file")
    parser.add_argument("--theorem", help="Target theorem name if pack has multiple theorems")
    args = parser.parse_args(argv)

    with open(args.llm_pack, "r", encoding="utf-8") as f:
        pack = json.load(f)
    with open(args.exposition, "r", encoding="utf-8") as f:
        text = f.read()

    receipt = audit_exposition(pack, text, theorem_name=args.theorem)
    sys.stdout.write(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
    return {"GROUNDED_PASS": 0, "GROUNDING_VIOLATION": 1, "REVIEW_REQUIRED": 2}[receipt["verdict"]]


if __name__ == "__main__":
    raise SystemExit(main())
