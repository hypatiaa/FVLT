"""Exercise the packaged stdio server or an isolated Hermes Agent profile."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SERVER = HERE.parent / "fvlt-fourier"
KEY = "fvlt-fourier"
PREFIX = "mcp__fvlt_fourier__"
CASES = json.loads((HERE / "examples.json").read_text(encoding="utf-8"))
GUIDES = HERE / "guides"
SAGE = "DirichletLFunction"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def settings():
    import shutil
    env = {"PYTHONUTF8": "1"}
    node = shutil.which(os.environ.get("FVLT_NODE") or "node")
    if node:
        env["FVLT_NODE"] = str(Path(node).absolute())
    if os.environ.get("FVLT_SAGE_PYTHON"):
        env["FVLT_SAGE_PYTHON"] = os.environ["FVLT_SAGE_PYTHON"]
    return {"mcp_servers": {KEY: {
        "command": sys.executable, "args": ["-B", str(SERVER / "mcp_server.py")],
        "cwd": str(SERVER), "enabled": True, "env": env, "timeout": 100,
    }}, "skills": {"external_dirs": [str(GUIDES)]}}


def guide_names():
    names, calls = set(), []
    for path in sorted(GUIDES.glob("*/SKILL.md")):
        text = path.read_text(encoding="utf-8")
        require(text.startswith("---\nname: " + path.parent.name + "\n"), "Guide name mismatch")
        require("(8) Humility" in text, "Incomplete principles")
        names.add(path.parent.name)
        calls.extend(re.findall(PREFIX + r"(\w+)", text))
    require(len(names) == 7 and len(CASES) == 34 and sorted(calls) == sorted(CASES),
            "Expected seven guides covering the 34 tools exactly once")
    return names


def validate(name, r):
    require(isinstance(r, dict) and r and "error" not in r, f"{name} returned {str(r)[:240]}")
    controls = {
        "DivisorCAT0": lambda: r["cube_complex_X_N"]["f_vector"] == [30, 59, 38, 8],
        SAGE: lambda: r["character"] == "chi4" and abs(float(r["L"]["re"]) - 0.915965594177219) < 1e-12,
        "GramPairing": lambda: r["moves_marked"] and not r["pairing_detects_movement"],
        "FockDegreewiseProjection": lambda: r["projected_squared_norm"] == "1",
        "Prop5_2TupleInspector": lambda: r["weighted_gram"]["status"] == "equal",
        "RandomPick": lambda: r["draws"] == [12],
        "VirasoroReadout": lambda: r["input_tail_norm_squared"] == "1/4",
    }
    require(name not in controls or controls[name](), f"{name} control failed")
    print("PASS", name, flush=True)


def stdio(sage):
    guide_names()
    config = settings()["mcp_servers"][KEY]
    calls = [n for n in CASES if sage or n != SAGE]
    requests = [
        {"id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18",
         "capabilities": {}, "clientInfo": {"name": "hermes-fvlt-check", "version": "1"}}},
        {"method": "notifications/initialized"},
        {"id": 2, "method": "tools/list"},
    ] + [{"id": i, "method": "tools/call", "params": {"name": n, "arguments": CASES[n]}}
         for i, n in enumerate(calls, 3)]
    payload = "".join(json.dumps({"jsonrpc": "2.0", **r}) + "\n" for r in requests)
    p = subprocess.run([config["command"], *config["args"]], cwd=SERVER,
                       env={**os.environ, **config["env"]}, input=payload, stdout=subprocess.PIPE,
                       encoding="utf-8", timeout=200, check=True)
    replies = [json.loads(s) for s in p.stdout.splitlines()]
    require([r.get("id") for r in replies] == list(range(1, len(calls)+3)), "Missing or extra responses")
    require(replies[0]["result"]["serverInfo"]["version"] == "0.22.1", "Expected FVLT 0.22.1")
    tools = replies[1]["result"]["tools"]
    require(sorted(t["name"] for t in tools if t["inputSchema"]) == sorted(CASES), "Schema mismatch")
    print("34 MCP schemas and seven guides verified")
    for n, response in zip(calls, replies[2:]):
        result = response["result"]
        data = json.loads(result["content"][0]["text"])
        require(not result.get("isError"), f"{n}: {str(data)[:240]}")
        validate(n, data)
    summary(sage)


def summary(sage):
    print("34/34 calls passed" if sage else "33/33 calls passed. SageMath call skipped. Use --sage to require it.")


def hermes_probe(sage):
    from tools.mcp.manager import discover_mcp_tools, shutdown_all_managers
    from tools.registry import registry
    from tools.toolsets import resolve_toolset
    from tools.skills_tool import find_all_skills
    try:
        discover_mcp_tools(allowed_mcp_names=[KEY])
        expected = {PREFIX+n for n in CASES}
        require(set(registry.get_tool_names_for_toolset("mcp-"+KEY)) == expected, "Hermes tool mismatch")
        require(set(resolve_toolset(KEY)) == expected, "Hermes alias mismatch")
        require({d["function"]["name"] for d in registry.get_definitions(expected, quiet=True)}
                == expected, "Hermes schemas unavailable")
        require(guide_names() <= {s["name"] for s in find_all_skills()}, "Hermes guide discovery failed")
        print("Hermes found 34 tools and seven guides")
        for name, args in CASES.items():
            if name == SAGE and not sage:
                continue
            out = registry.dispatch(PREFIX+name, args)
            if isinstance(out, str):
                out = json.loads(out)
            require(isinstance(out, dict) and "error" not in out and "result" in out,
                    f"{name}: {str(out)[:240]}")
            data = out.get("structuredContent", out["result"])
            validate(name, json.loads(data) if isinstance(data, str) else data)
        summary(sage)
    finally:
        shutdown_all_managers()


def isolated(runtime, sage):
    with tempfile.TemporaryDirectory(prefix="Hermes FVLT ") as temp:
        base = Path(temp)
        (base/"config.yaml").write_text(json.dumps(settings()), encoding="utf-8")
        env = dict(os.environ, HERMES_HOME=temp, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1",
                   TMP=temp, TEMP=temp, TMPDIR=temp)
        cmd = [runtime, "-B", str(Path(__file__).resolve()), "--probe"]
        subprocess.run(cmd + (["--sage"] if sage else []), cwd=temp, env=env, timeout=240, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sage", action="store_true", help="also require a working SageMath backend")
    parser.add_argument("--hermes-python", help="Hermes Agent's own Python interpreter")
    parser.add_argument("--probe", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.probe:
        hermes_probe(args.sage)
    elif args.hermes_python:
        isolated(args.hermes_python, args.sage)
    else:
        stdio(args.sage)
