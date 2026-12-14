"""Read-only adapter for the shared exact integer matching engine."""
from collections import Counter
import json
import gzip
import hashlib
from pathlib import Path
import subprocess

from engine import ToolError
from shell_node import shell_node


def bounded(low, high):
    return {"type": "integer", "minimum": low, "maximum": high}


MAX_X = 80_000_000
PROPERTIES = {
    "cutoff": {**bounded(1, MAX_X), "default": 73_791_943},
    "radius": {**bounded(0, MAX_X), "default": 12_288},
    "radius_mode": {"type":"string", "enum":["integer","sqrt_cutoff"], "default":"integer"},
    "mode": {"type": "string", "enum": ["fixed", "optimal"], "default": "fixed"},
    "stratum": {"type": "string", "enum": ["none", "gcd", "gap", "kernel", "rank", "total_rank"]},
    "include_scan": {"type": "boolean", "default": False},
    "offset": bounded(0, MAX_X), "limit": bounded(0, 100),
    "gcd_value": bounded(1, MAX_X), "gap": bounded(1, MAX_X),
    "kernel": bounded(1, MAX_X**2), "rank": bounded(0, 32),
}


DATA = Path(__file__).with_name("even_shell_data")


def recorded_scan(result, stratum):
    manifest = json.loads((DATA / "EXCURSION_FIXTURES.json").read_bytes())
    x, d = result["cutoff"], result["radius"]
    key = {"rank":"primitive_rank", "kernel":"primitive_kernel"}.get(stratum, stratum)
    out = {"start":manifest["start_cutoff"], "end":manifest["end_cutoff"],
           "cutoffs":manifest["number_of_cutoffs"],
           "fixed_radius_summary":next((r for r in manifest["radius_summaries"] if r["radius"] == d), None),
           "optimal_root_landmark":next((r for r in manifest["optimal_square_root_checkpoints"] if r["x"] == x), None),
           "recorded_group_bins":[r for r in manifest["stratum_bins"] if r["class"] == key and r["x"] == x],
           "grouped_radius_summary":next((r for r in manifest["grouped_radius_summaries"] if r["class"] == key and r["radius"] == d), None)}
    trace = next((t for t in manifest["traces"] if t["radius"] == d), None)
    if trace and out["start"] <= x <= out["end"]:
        packed = (DATA / trace["file"]).read_bytes()
        if hashlib.sha256(packed).hexdigest() != trace["sha256"]:
            raise ToolError("FIXTURE_ERROR", "Excursion trace digest mismatch.")
        data = gzip.decompress(packed)[:x-out["start"]]
        frequencies = Counter(data)
        initial = trace["start_state"]
        def count(name, divisor):
            gain = sum((value // divisor % 3) * times for value, times in frequencies.items())
            return initial[name] + gain - len(data)
        p, n, k = count("positive",1), count("negative",3), count("matched",9)
        boundary = int(data[-1]) // 27 - 2 if len(data) else initial["boundary"]
        row = {"positive":p, "negative":n, "paired_shell_pairs":k, "boundary":boundary,
               "signed_remainder":2*(p-n)+boundary, "absolute_unmatched":2*(p+n-2*k)+abs(boundary)}
        if result["mode"] == "fixed" and any(result[k] != v for k,v in row.items()):
            raise ToolError("REPLAY_MISMATCH", "The exact readout disagrees with the recorded cutoff.")
        out["fixed_trace_at_cutoff"] = row
    return out


def even_shell_imbalance(include_scan=False, **kwargs):
    node = shell_node()
    if not node:
        raise ToolError("MISSING_DEPENDENCY", "EvenShellImbalance requires Node.js with BigInt support.")
    try:
        proc = subprocess.run([node, str(Path(__file__).with_suffix(".js"))],
                              input=json.dumps(kwargs), capture_output=True, text=True, timeout=90)
    except subprocess.TimeoutExpired as exc:
        raise ToolError("COMPUTATION_TIMEOUT", "Even-shell computation exceeded 90 seconds.") from exc
    if proc.returncode:
        raise ToolError("SHELL_ERROR", proc.stderr.strip() or "Even-shell engine failed.")
    result = json.loads(proc.stdout)
    if include_scan:
        result["recorded_scan"] = recorded_scan(result, kwargs.get("stratum"))
    return result
