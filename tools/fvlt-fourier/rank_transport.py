"""MCP adapter for exact, grid-free bipartite transport of Möbius shells."""
import json
from pathlib import Path
import subprocess

from engine import ToolError
from shell_node import shell_node

PROPERTIES = {
    "cutoff": {"type":"integer","minimum":1,"maximum":80_000_000,"default":73_791_943},
    "policy": {"type":"integer","enum":[0,1,2],"default":1,
               "description":"Same-rank edges always apply. 0 adds 4→2/6; 1 also adds 8→6; 2 also adds 8→10."},
    "radius": {"type":"integer","minimum":0,"maximum":80_000_000,"default":9000,
               "description":"Integer distance for a radius probe, or starting guess for critical search."},
    "operation":{"type":"string","enum":["radius","sqrt_cutoff","critical","unrestricted"],"default":"radius"},
    "recompute":{"type":"boolean","default":False,"description":"Recompute even when a packaged exact replay is available."},
}

def rank_shell_transport(cutoff=73_791_943, policy=1, radius=9000, operation="radius", recompute=False):
    args = dict(cutoff=cutoff, policy=policy, radius=radius, operation=operation)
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
    return {**json.loads(result.stdout), "source": "fresh finite computation"}
