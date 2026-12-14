"""MCP adapter for exact, grid-free bipartite transport of Möbius shells."""
import json
from fractions import Fraction
from pathlib import Path
import subprocess

from engine import ToolError, _require_int
from rank_transport_policy3 import fresh_point, saved_point
from shell_node import shell_node

JS_LIMIT = 80_000_000
NATIVE_LIMIT = 500_000_000
OPS = ("radius", "sqrt_cutoff", "scaled_sqrt_cutoff", "critical", "unrestricted")

PROPERTIES = {
    "cutoff": {"type":"integer","minimum":1,"maximum":NATIVE_LIMIT,"default":73_791_943,
               "description":"Above 80 million, use policy 3 with scaled_sqrt_cutoff."},
    "policy": {"type":"integer","enum":[0,1,2,3],"default":1,
               "description":"Same-rank edges always apply. 0 adds 4→2/6, 1 adds 8→6, 2 adds 8→10, and 3 adds 10→8."},
    "radius": {"type":"integer","minimum":0,"maximum":80_000_000,"default":9000,
               "description":"Integer distance for a radius probe, or starting guess for critical search."},
    "operation":{"type":"string","enum":list(OPS),"default":"radius"},
    "radius_numerator":{"type":"integer","minimum":1,"maximum":10_000_000,"default":1151,
                        "description":"Numerator of the exact multiplier on sqrt(X) for scaled_sqrt_cutoff."},
    "radius_denominator":{"type":"integer","minimum":1,"maximum":10_000_000,"default":1000,
                          "description":"Denominator of the multiplier, which must be at most 2."},
    "recompute":{"type":"boolean","default":False,"description":"Recompute even when a packaged exact replay is available."},
}

def _scope(result):
    return {**result, "scope": "unconditional exact finite cutoff", "uniform_bound": "open",
            "units": {"shell_counts": "shells", "hall_deficiency": "positive shells", "hall_allowance": "positive shells",
                      "absolute_unmatched": "units of Möbius weight including absolute boundary", "boundary": "signed units of Möbius weight",
                      "signed_remainder": "signed units of Möbius weight"}}


def _add_hall_totals(optimum, boundary, budget):
    p = optimum["matched_pairs"] + optimum["unmatched_positive"]
    n = optimum["matched_pairs"] + optimum["unmatched_negative"]
    optimum["hall_deficiency"] = optimum["unmatched_positive"]
    optimum["hall_allowance"] = min(p, (budget - 2 * (n - p) - abs(boundary)) // 4)


def rank_shell_transport(cutoff=73_791_943, policy=1, radius=9000, operation="radius", recompute=False,
                         radius_numerator=1151, radius_denominator=1000):
    _require_int(cutoff, "cutoff", 1, NATIVE_LIMIT)
    _require_int(policy, "policy", 0, 3)
    _require_int(radius, "radius", 0, JS_LIMIT)
    _require_int(radius_numerator, "radius_numerator", 1, 10_000_000)
    _require_int(radius_denominator, "radius_denominator", 1, 10_000_000)
    if operation not in OPS:
        raise ToolError("INVALID_ARGUMENT", "Unknown rank transport operation.")
    if not isinstance(recompute, bool):
        raise ToolError("INVALID_ARGUMENT", "recompute must be boolean.")
    ratio = Fraction(radius_numerator, radius_denominator)
    if operation == "scaled_sqrt_cutoff" and ratio > 2:
        raise ToolError("OUT_OF_RANGE", "The radius multiplier must be at most 2.")
    if cutoff > JS_LIMIT:
        if policy != 3 or operation != "scaled_sqrt_cutoff":
            raise ToolError("OUT_OF_RANGE", "Cutoffs above 80 million require policy 3 and scaled_sqrt_cutoff.")
        result = saved_point(cutoff) if not recompute and ratio == Fraction(1151, 1000) else None
        if result is None:
            result = fresh_point(cutoff, ratio.numerator, ratio.denominator)
        return _scope({"cutoff": cutoff, "policy": policy, "operation": operation,
                       "radius": {"numerator": ratio.numerator, "denominator": ratio.denominator,
                                  "formula": "(numerator/denominator)*sqrt(X)"}, **result})

    args = dict(cutoff=cutoff, policy=policy, radius=radius, operation=operation,
                radius_numerator=ratio.numerator, radius_denominator=ratio.denominator)
    if not recompute:
        fixture = Path(__file__).with_name("rank_transport_landmarks.json")
        if fixture.is_file():
            for result in json.loads(fixture.read_bytes()):
                if (result["cutoff"], result["policy"], result["operation"]) == (cutoff, policy, operation):
                    if operation != "radius" or result["radius"] == radius:
                        return {**result, "source": "packaged exact replay"}
    node = shell_node()
    if not node:
        raise ToolError("MISSING_DEPENDENCY", "Fresh rank transport requires Node.js with BigInt.")
    worker = Path(__file__).with_name("rank_transport_worker.js")
    try:
        result = subprocess.run([node, str(worker)], input=json.dumps(args), text=True,
                                encoding="utf-8", capture_output=True, timeout=3600)
    except subprocess.TimeoutExpired as exc:
        raise ToolError("COMPUTATION_TIMEOUT", "The fresh matching exceeded one hour.") from exc
    if result.returncode:
        raise ToolError("TRANSPORT_ERROR", result.stderr.strip() or "Rank transport worker failed.")
    output = {**json.loads(result.stdout), "source": "fresh finite computation"}
    if policy == 3 or operation == "scaled_sqrt_cutoff":
        if "optimum" in output:
            _add_hall_totals(output["optimum"], output["boundary"], output["sqrt_budget_floor"])
        if output.get("critical", {}).get("status") == "attained":
            critical = output["critical"]
            for marker in ("at", "strictly_below"):
                if marker in critical:
                    _add_hall_totals(critical[marker], output["boundary"], output["sqrt_budget_floor"])
        return _scope(output)
    return output
