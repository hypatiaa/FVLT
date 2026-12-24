"""Regression tests for FVLT Fourier 0.25.1 fixes (H1-H3, M1-M4). Uses temporary data only."""
import hashlib
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
from pathlib import Path

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf8")

HERE = Path(__file__).resolve().parent


def rpc_session(requests, env_overrides=None):
    env = os.environ.copy()
    if env_overrides:
        env.update(env_overrides)
    payload = "\n".join(json.dumps(r) for r in requests) + "\n"
    proc = subprocess.run(
        [sys.executable, "-B", str(HERE / "mcp_server.py")],
        input=payload,
        capture_output=True,
        encoding="utf8",
        timeout=60,
        env=env,
        check=True,
    )
    return [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]


def call_tool(name, arguments, env_overrides=None):
    resps = rpc_session(
        [
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "test", "version": "0"}}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": name, "arguments": arguments}},
        ],
        env_overrides=env_overrides,
    )
    return resps[0]["result"], resps[1]["result"]


def parse_tool_result(res):
    return json.loads(res["content"][0]["text"])


def test_h1_isolated_prediction_mode(tmp_db):
    curator_env = {"FVLT_JEPA_DB": str(tmp_db)}
    isolated_env = {"FVLT_JEPA_DB": str(tmp_db), "FVLT_JEPA_ISOLATED": "1"}

    # Isolated server still lists all 44 tools and announces isolated mode
    resps = rpc_session(
        [
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "test", "version": "0"}}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
        ],
        env_overrides=isolated_env,
    )
    assert "FVLT_JEPA_ISOLATED=1" in resps[0]["result"]["instructions"]
    assert len(resps[1]["result"]["tools"]) == 44

    # KnotPhase predict works, reveal is blocked in isolated mode
    _, kp_pred = call_tool("KnotPhase", {"operation": "predict", "x": 1418, "seed": 731}, isolated_env)
    assert not kp_pred["isError"]
    commit = parse_tool_result(kp_pred)["commitment"]
    _, kp_rev = call_tool("KnotPhase", {"operation": "reveal", "x": 1418, "seed": 731, "commitment": commit}, isolated_env)
    assert kp_rev["isError"] and parse_tool_result(kp_rev)["error"] == "ISOLATED_MODE"

    # JEPA mask is blocked in isolated mode
    _, mask_iso = call_tool("JEPA", {"operation": "mask", "cutoffs": [1418]}, isolated_env)
    assert mask_iso["isError"] and parse_tool_result(mask_iso)["error"] == "ISOLATED_MODE"

    # Two-session workflow: curator masks -> isolated predicts & freezes -> isolated blocked on reveal -> curator reveals & scores
    _, mask_cur = call_tool("JEPA", {"operation": "mask", "cutoffs": [1418]}, curator_env)
    assert not mask_cur["isError"]
    mask_data = parse_tool_result(mask_cur)
    trial = mask_data["trial"]
    assert mask_data["visible"]["metric"] == "upper_bound"
    assert mask_data["visible"]["target_quantity"] == "positive_excess"

    _, obs = call_tool("JEPA", {"operation": "observe", "trial": trial}, isolated_env)
    assert not obs["isError"]
    _, pred = call_tool("JEPA", {"operation": "predict", "reading": "KnotPhase.positive_excess/v1", "trial": trial, "method": "median", "assumptions": "signed"}, isolated_env)
    assert not pred["isError"]
    _, frz = call_tool("JEPA", {"operation": "freeze", "trial": trial, "reading":"KnotPhase.positive_excess/v1", "fidelity_receipt":parse_tool_result(call_tool("JEPA", {"operation":"fidelity","reading":"KnotPhase.positive_excess/v1","trial":trial}, isolated_env)[1])["receipt"]}, isolated_env)
    assert not frz["isError"]
    freeze_receipt = parse_tool_result(frz)["receipt"]

    # H2: audit before reveal redacts freeze receipt
    _, aud_pre = call_tool("JEPA", {"operation": "audit", "trial": trial}, isolated_env)
    aud_pre_data = parse_tool_result(aud_pre)
    assert aud_pre_data["chain_valid"] is True
    assert aud_pre_data["events"][2]["op"] == "freeze"
    assert aud_pre_data["events"][2]["receipt"] == "<withheld until reveal>"

    # Isolated session cannot reveal even with freeze receipt
    _, rev_iso = call_tool("JEPA", {"operation": "reveal", "trial": trial, "commitment": freeze_receipt}, isolated_env)
    assert rev_iso["isError"] and parse_tool_result(rev_iso)["error"] == "ISOLATED_MODE"

    # Curator cannot reveal with redacted string, can reveal with real freeze receipt
    _, rev_bad = call_tool("JEPA", {"operation": "reveal", "trial": trial, "commitment": "<withheld until reveal>"}, curator_env)
    assert rev_bad["isError"]
    _, rev_ok = call_tool("JEPA", {"operation": "reveal", "trial": trial, "commitment": freeze_receipt}, curator_env)
    assert not rev_ok["isError"]
    assert parse_tool_result(rev_ok)["target"] == [1606]

    # Audit after reveal restores full freeze receipt
    _, aud_post = call_tool("JEPA", {"operation": "audit", "trial": trial}, curator_env)
    aud_post_data = parse_tool_result(aud_post)
    assert aud_post_data["events"][2]["receipt"] == freeze_receipt


def test_h2_db_env_and_legacy_ledger(tmp_db):
    assert tmp_db.is_file()
    assert not (HERE.parent / "jepa-v1.sqlite3").exists()

    # Legacy ledger compatibility: metric='upper bound on positive_excess' still formalizes with <=
    import jepa
    old_db = jepa.DB
    try:
        jepa.DB = tmp_db
        res = jepa.run("mask", cutoffs=[1418])
        t = res["trial"]
        # Rewrite the stored event cleanly with legacy metric string and valid hash chain
        with sqlite3.connect(tmp_db) as db:
            raw = db.execute("SELECT data FROM events WHERE id=? AND seq=0", (t,)).fetchone()[0]
            ev = json.loads(raw)
            ev["data"]["public"]["metric"] = "upper bound on positive_excess"
            ev["data"]["public"].pop("target_quantity", None)
            new_raw = jepa.pack(ev)
            new_h = jepa.sha(ev)
            db.execute("UPDATE events SET data=?, digest=? WHERE id=? AND seq=0", (new_raw, new_h, t))
        db.close()
        jepa.run("predict", t, reading="KnotPhase.positive_excess/v1", method="legacy", assumptions="compat")
        h = jepa.run("freeze",t,reading="KnotPhase.positive_excess/v1",fidelity_receipt=jepa.run("fidelity",t,reading="KnotPhase.positive_excess/v1")["receipt"])["receipt"]
        jepa.run("reveal", t, commitment=h)
        f = jepa.run("formalize", t)
        assert f["holds"] is True and "≤" in f["lean"]
    finally:
        jepa.DB = old_db


def test_h3_paired_fourier_error_codes_and_m3_sign():
    _, bad37 = call_tool("PairedFourier", {"operation": "curve37", "p": 37})
    assert bad37["isError"]
    err = parse_tool_result(bad37)
    assert err["error"] == "INVALID_ARGUMENT", f"Expected INVALID_ARGUMENT, got {err}"

    _, nonprime = call_tool("PairedFourier", {"operation": "pair", "p": 4, "q": 7})
    assert nonprime["isError"] and parse_tool_result(nonprime)["error"] == "INVALID_ARGUMENT"

    _, ok = call_tool("PairedFourier", {"operation": "pair", "p": 3, "q": 7})
    assert not ok["isError"]
    data = parse_tool_result(ok)
    assert "exp(+2*pi*i*t)" in data["phase_convention"]
    assert "structuredContent" in ok


def test_m1_formalize_l1_and_whitespace(tmp_db):
    env = {"FVLT_JEPA_DB": str(tmp_db)}
    # Whitespace-only visible must be rejected
    _, ws = call_tool("JEPA", {"operation": "mask", "definition": "L1", "visible": "   ", "target": [7, -3], "baseline": [0, 0]}, env)
    assert ws["isError"] and parse_tool_result(ws)["error"] == "INVALID_ARGUMENT"

    # Better-than-baseline prediction: L1=1 <= baseline L1=10 -> holds=True
    _, m1 = call_tool("JEPA", {"operation": "mask", "definition": "L1", "visible": "l1-pass", "target": [7, -3], "baseline": [0, 0], "metric": "absolute_error_sum"}, env)
    t1 = parse_tool_result(m1)["trial"]
    call_tool("JEPA", {"operation": "predict", "reading": "L1", "trial": t1, "values": [6, -3], "method": "m", "assumptions": "a"}, env)
    h1 = parse_tool_result(call_tool("JEPA", {"operation": "freeze", "trial": t1, "reading":"L1", "fidelity_receipt":parse_tool_result(call_tool("JEPA", {"operation":"fidelity","reading":"L1","trial":t1}, env)[1])["receipt"]}, env)[1])["receipt"]
    call_tool("JEPA", {"operation": "reveal", "trial": t1, "commitment": h1}, env)
    f1 = parse_tool_result(call_tool("JEPA", {"operation": "formalize", "trial": t1}, env)[1])
    assert f1["holds"] is True
    assert "Int.natAbs" in f1["lean"] and "¬" not in f1["lean"]

    # Worse-than-baseline prediction: L1=13 > baseline L1=10 -> holds=False
    _, m2 = call_tool("JEPA", {"operation": "mask", "definition": "L1", "visible": "l1-fail", "target": [7, -3], "baseline": [0, 0], "metric": "absolute_error_sum"}, env)
    t2 = parse_tool_result(m2)["trial"]
    call_tool("JEPA", {"operation": "predict", "reading": "L1", "trial": t2, "values": [20, -3], "method": "m", "assumptions": "a"}, env)
    h2 = parse_tool_result(call_tool("JEPA", {"operation": "freeze", "trial": t2, "reading":"L1", "fidelity_receipt":parse_tool_result(call_tool("JEPA", {"operation":"fidelity","reading":"L1","trial":t2}, env)[1])["receipt"]}, env)[1])["receipt"]
    call_tool("JEPA", {"operation": "reveal", "trial": t2, "commitment": h2}, env)
    f2 = parse_tool_result(call_tool("JEPA", {"operation": "formalize", "trial": t2}, env)[1])
    assert f2["holds"] is False
    assert "Int.natAbs" in f2["lean"] and "¬" in f2["lean"]


def test_m2_and_m4_metadata_and_clean_strings(tmp_db):
    # M2: mcp.example.json uses two placeholders matching README.md
    cfg = json.loads((HERE / "mcp.example.json").read_text(encoding="utf8"))
    entry = cfg["mcpServers"]["fvlt-fourier"]
    assert entry["command"] == "/ABSOLUTE/PATH/TO/python"
    assert entry["args"] == ["-B", "/ABSOLUTE/PATH/mcp_server.py"]

    # M4: all 44 tools have annotations; JEPA/FormulaAudit are non-readonly; structuredContent present
    resps = rpc_session([
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "test", "version": "0"}}},
        {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
    ])
    tools = resps[1]["result"]["tools"]
    assert len(tools) == 44
    by_name = {t["name"]: t for t in tools}
    for t in tools:
        ann = t.get("annotations")
        assert isinstance(ann, dict), f"Missing annotations on {t['name']}"
        assert set(ann.keys()) == {"readOnlyHint", "idempotentHint", "destructiveHint", "openWorldHint"}
    assert by_name["JEPA"]["annotations"]["readOnlyHint"] is False
    assert by_name["FormulaAudit"]["annotations"]["readOnlyHint"] is False
    assert by_name["PairedFourier"]["annotations"]["readOnlyHint"] is True
    assert "Nucleus" not in by_name["PairedFourier"]["description"]
    assert "exp(+2*pi*i*t)" in by_name["PairedFourier"]["description"]
    assert "SCOUT" not in (HERE / "fourier" / "rank_transport_policy3_independent.cpp").read_text(encoding="utf8")

    # structuredContent check on all 6 mcp_server.py-registered tools
    env = {"FVLT_JEPA_DB": str(tmp_db)}
    for name, args in [
        ("StageReplay", {"operation": "verify"}),
        ("DagExport", {"operation": "verify"}),
        ("FormulaAudit", {"operation": "controls"}),
        ("PairedFourier", {"operation": "pair"}),
        ("KnotPhase", {"operation": "predict", "x": 1418, "seed": 731}),
        ("JEPA", {"operation": "mask", "cutoffs": [1418]}),
    ]:
        _, r = call_tool(name, args, env)
        assert not r["isError"], f"{name} failed: {r}"
        assert "structuredContent" in r, f"Missing structuredContent on {name}"

    # catalog.json exact match with live tools/list
    catalog = json.loads((HERE / "catalog.json").read_text(encoding="utf8"))
    assert catalog == tools, "catalog.json does not match live tools/list"


def main():
    with tempfile.TemporaryDirectory() as folder:
        tmp_db = Path(folder) / "jepa-reg.sqlite3"
        test_h1_isolated_prediction_mode(tmp_db)
        test_h2_db_env_and_legacy_ledger(tmp_db)
        test_h3_paired_fourier_error_codes_and_m3_sign()
        test_m1_formalize_l1_and_whitespace(tmp_db)
        test_m2_and_m4_metadata_and_clean_strings(tmp_db)
    print("PASS all H1-H3 and M1-M4 regression tests")


if __name__ == "__main__":
    main()
