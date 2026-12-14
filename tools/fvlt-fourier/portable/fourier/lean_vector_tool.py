"""FVLT read-only adapter for translating Lean theorem vectors."""

from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

from engine import ToolError
from lean_est import render_theorem
from lean_vector_core.expr_vector_codec import (
    CodecError, Expr, decode_expr, decode_packet, load_packet, parse_canonical_decimal_int,
)
from lean_vector_core.vector_to_nl import build_llm_pack, translate_packets
from lean_vector_core.verify_exposition import audit_exposition, canonical_exposition


DATA = Path(__file__).with_name("lean_vector_core") / "fixtures"
CORPORA = {"init": "Lean Init theorem examples", "dice": "FVLT exact Dice theorems"}
MAX_PACKETS = 16
MAX_COORDS = 20_000
MAX_EXPR_OCCURRENCES = 18_000
MAX_TEXT = 240_000
MAX_RESULT = 250_000
OPERATIONS = ["catalog", "translate", "audit", "export_packet"]

PROPERTIES = {
    "operation": {"type": "string", "enum": OPERATIONS, "default": "catalog"},
    "corpus": {"type": "string", "enum": list(CORPORA),
               "description": "A bundled library with a Lean kernel replay receipt."},
    "theorem": {"type": "string", "maxLength": 300,
                "description": "Exact fully qualified name. Omit for a batch translation."},
    "packets": {"type": "array", "items": {"type": "object"}, "minItems": 1, "maxItems": MAX_PACKETS,
                "description": "v1/v2 declaration packets exported from a compiled Lean library."},
    "register": {"type": "string", "enum": ["est", "ste"], "default": "est",
                 "description": "EST theorem prose or short STE-inspired sentences."},
    "output": {"type": "string", "enum": ["theorem", "proof_ir", "canonical"], "default": "theorem"},
    "exposition": {"type": "string", "maxLength": MAX_TEXT,
                   "description": "Text for the audit operation."},
}


@lru_cache(maxsize=len(CORPORA))
def _bundled(corpus):
    pins = json.loads((DATA.parent / "UPSTREAM.json").read_bytes())["source_shas"]
    contents = {}
    for suffix in (".llm_pack.json", "_closure.jsonl", ".kernel.json"):
        name = corpus + suffix
        contents[suffix] = (DATA / name).read_bytes()
        if sha256(contents[suffix]).hexdigest() != pins[f"fixtures/{name}"]:
            raise ToolError("FIXTURE_ERROR", f"The packaged Lean fixture {name} failed its digest check.")
    pack = json.loads(contents[".llm_pack.json"])
    records = [json.loads(line) for line in contents["_closure.jsonl"].splitlines() if line.strip()]
    audit = json.loads(contents[".kernel.json"])
    by_name = {".".join(segment[1] for segment in p["name"]): p for p in records}
    reports = {".".join(s[1] for s in r["packet"]["name"]): r for r in audit["declarations"]}
    for entry in pack["theorems"]:
        name = entry["name"]
        report = reports[name]
        if report["packet"] != by_name[name] or entry["kernel_receipt"] != {
            "module": audit["module"], "leanVersion": audit["leanVersion"],
            "kernelRechecked": report["kernelRechecked"], "transitiveAxioms": report["transitiveAxioms"],
        }:
            raise ToolError("FIXTURE_ERROR", f"The packaged replay receipt differs for {name}.")
    return pack, by_name


def _bounded_tree(expr, cache, depth=1):
    """Count expanded expression visits before the renderer walks a DAG."""
    if depth > 120:
        raise ToolError("OUT_OF_RANGE", "An expression exceeds the translation depth limit.")
    key = id(expr)
    if key not in cache:
        count, height = 1, 1
        for child in expr.args:
            if isinstance(child, Expr):
                visits, child_height = _bounded_tree(child, cache, depth + 1)
                count += visits
                height = max(height, child_height + 1)
                if count > MAX_EXPR_OCCURRENCES:
                    raise ToolError("OUT_OF_RANGE", "A shared expression expands beyond the translation budget.")
        cache[key] = (count, height)
    count, height = cache[key]
    if depth + height - 1 > 120:
        raise ToolError("OUT_OF_RANGE", "An expression exceeds the translation depth limit.")
    return count, height


def _user_corpus(records):
    if not 1 <= len(records) <= MAX_PACKETS:
        raise ToolError("OUT_OF_RANGE", f"Supply 1–{MAX_PACKETS} declaration packets per call.")
    total_coords = 0
    total_visits = 0
    packets = []
    types = {}
    for raw in records:
        if not isinstance(raw, dict):
            raise ToolError("INVALID_ARGUMENT", "Each declaration packet must be an object.")
        if len(json.dumps(raw, ensure_ascii=False)) > 180_000:
            raise ToolError("OUT_OF_RANGE", "A declaration packet exceeds the text budget.")
        for field in ("type", "value"):
            vector = raw.get(field)
            if isinstance(vector, list):
                total_coords += len(vector)
        if total_coords > MAX_COORDS:
            raise ToolError("OUT_OF_RANGE", f"The packet batch exceeds {MAX_COORDS} coordinates.")
        packet = load_packet(raw)
        decoded = decode_packet(packet)
        for expr in (decoded.type_expr, decoded.value_expr):
            if expr is not None:
                total_visits += _bounded_tree(expr, {})[0]
        if total_visits > MAX_EXPR_OCCURRENCES:
            raise ToolError("OUT_OF_RANGE", "The packet batch exceeds the expanded translation budget.")
        name = packet.name.to_display()
        if name in types:
            raise ToolError("INVALID_ARGUMENT", f"Duplicate declaration {name}.")
        types[name] = decoded.type_expr
        packets.append(packet)
    return build_llm_pack(translate_packets(packets, include_helpers=True)), types


def _selection(pack, theorem):
    known = [entry for entry in pack["theorems"] if entry["kind"] == "theorem"]
    if theorem is None:
        return known
    hit = [entry for entry in known if entry["name"] == theorem]
    if not hit:
        raise ToolError("UNKNOWN_THEOREM", f"No theorem named {theorem!r} is available in this input.")
    return hit


def lean_vector_translator(
    operation="catalog", corpus=None, theorem=None, packets=None,
    register="est", output="theorem", exposition=None,
):
    if theorem is not None and not 1 <= len(theorem) <= 300:
        raise ToolError("OUT_OF_RANGE", "The theorem name must contain 1–300 characters.")
    if corpus is not None and packets is not None:
        raise ToolError("INVALID_ARGUMENT", "Select a bundled corpus or supply declaration packets.")
    if exposition is not None and operation != "audit":
        raise ToolError("INVALID_ARGUMENT", "An exposition belongs to the audit operation.")
    if operation == "catalog":
        if theorem is not None or packets is not None:
            raise ToolError("INVALID_ARGUMENT", "Catalog takes an optional corpus selector.")
        names = [corpus] if corpus is not None else list(CORPORA)
        return {
            "operations": OPERATIONS,
            "default_register": "est",
            "corpora": {name: {"label": CORPORA[name], "theorems": [
                entry["name"] for entry in _selection(_bundled(name)[0], None)
            ]} for name in names},
            "library_input": "Pass declaration packets from a compiled Lean library to translate a batch.",
        }
    try:
        if packets is not None:
            pack, types = _user_corpus(packets)
            raw = None
        elif corpus in CORPORA:
            pack, raw = _bundled(corpus)
            types = None
        else:
            raise ToolError("INVALID_ARGUMENT", "Supply a corpus or Lean declaration packets.")
        selected = _selection(pack, theorem)
        if not selected:
            raise ToolError("UNKNOWN_THEOREM", "The input contains no theorem declarations.")
        if operation == "audit":
            if len(selected) != 1 or exposition is None or not 1 <= len(exposition) <= MAX_TEXT:
                raise ToolError("INVALID_ARGUMENT", f"Audit requires one theorem and 1–{MAX_TEXT} characters of exposition.")
            return audit_exposition(pack, exposition, theorem_name=selected[0]["name"])
        if operation == "export_packet":
            if raw is None or len(selected) != 1:
                raise ToolError("INVALID_ARGUMENT", "Export requires one theorem from a bundled corpus.")
            return {"packet": raw[selected[0]["name"]], "kernel_receipt": selected[0]["kernel_receipt"]}
        if operation != "translate":
            raise ToolError("INVALID_ARGUMENT", "Unknown translator operation.")

        results = []
        for entry in selected:
            name = entry["name"]
            kernel = entry["kernel_receipt"]
            item = {"name": name, "formal_conclusion": entry["conclusion"], "binders": entry["binders"],
                    "kernel_receipt": kernel, "axiom_flags": entry["axioms_or_sorry_flags"]}
            if output == "proof_ir":
                item.update(steps=entry["steps"], allowed_symbols=entry["allowed_symbols"])
            elif output == "canonical":
                item["walkthrough"] = canonical_exposition(entry)
            else:
                if types is not None:
                    type_expr = types[name]
                else:
                    type_expr = decode_expr([parse_canonical_decimal_int(c) for c in raw[name]["type"]])
                item.update(render_theorem(type_expr, entry, style=register, dice=(corpus == "dice")))
            results.append(item)
        result = {
            "output": output,
            "register": "EST" if register == "est" else "STE-inspired",
            "provenance": "bundled Lean replay" if raw is not None else "caller-supplied structural vectors",
            "narrative_status": "generated theorem wording for review",
            "theorems": results,
        }
        if len(json.dumps(result)) > MAX_RESULT:
            raise ToolError("OUT_OF_RANGE", "Select one theorem or request a smaller packet batch.")
        return result
    except ToolError:
        raise
    except (CodecError, RecursionError, TypeError, ValueError) as exc:
        raise ToolError("INVALID_PACKET", f"Cannot translate the declaration packets: {exc}") from exc
