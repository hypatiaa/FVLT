"""Offline core smoke test for a new FVLT Fourier installation."""
from pathlib import Path
import hashlib, importlib.util, json, os, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parent

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def main():
    require(sys.version_info >= (3, 11), "Use Python 3.11 or newer.")
    require(importlib.util.find_spec("numpy") is not None,
            "Install requirements.txt with this interpreter first.")
    files = (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    for line in files:
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        require(path.is_relative_to(ROOT) and path.is_file() and
                hashlib.sha256(path.read_bytes()).hexdigest() == digest,
                "Missing or changed packaged file. Extract the archive again into a new folder.")
    rows = []
    def request(method, **params):
        rows.append(dict(jsonrpc="2.0", id=len(rows) + 1, method=method, params=params))
    def call(tool, **args):
        request("tools/call", name=tool, arguments=args)
    request("initialize", protocolVersion="2025-11-25", capabilities={},
            clientInfo={"name":"setup-check", "version":"1"})
    rows.append(dict(jsonrpc="2.0", method="notifications/initialized"))
    request("tools/list")
    call("Comparator", operation="list")
    names = sorted({p.stem for p in (ROOT / "targets").iterdir()
                    if p.suffix in {".prefix",".lean"} and p.stem not in {"CubicSupport","Mod9Energy"}})
    for name in names:
        call("Comparator", operation="show", challenge=name)
    call("Comparator", operation="show", challenge="invalid")
    call("JEPA", operation="mask", discovery=True, baseline=[0],
         visible="Independent installation smoke check", challenge="cubicIngham")
    with tempfile.TemporaryDirectory(prefix="fvlt check ") as temp:
        env = {k:v for k,v in os.environ.items() if not k.upper().startswith("FVLT_")}
        env.update(HOME=temp, USERPROFILE=temp, PYTHONUTF8="1",
                   FVLT_COMPARATOR_DIR=str(Path(temp) / "proofs"),
                   FVLT_JEPA_DB=str(Path(temp) / "trial.sqlite3"))
        p = subprocess.run([sys.executable, "-B", str(ROOT / "mcp_server.py")],
                input="".join(json.dumps(r)+"\n" for r in rows).encode("utf8"),
                cwd=temp, env=env, capture_output=True, timeout=90)
        require(p.returncode == 0, "The server did not start. Verify Python, NumPy and your temporary folder.")
        answers = [json.loads(line)["result"] for line in p.stdout.splitlines()]
        require(len(answers) == len(rows)-1, "Unexpected response count.")
        info, listing, catalog = answers[:3]
        tools = listing["tools"]
        require(info["serverInfo"]["version"]=="0.25.4" and len(tools)==44 and
                tools == json.loads((ROOT / "catalog.json").read_text(encoding="utf8")) and
                all(t.get("annotations") for t in tools), "Live tool metadata differs from catalog.json.")
        require(len(names)==17 and sorted(catalog["structuredContent"]["challenges"]) == names,
                "Challenge list mismatch.")
        for name, answer in zip(names, answers[3:-2]):
            body = answer["structuredContent"]
            require(body["challenge"]==name and body["target"], "Could not read " + name)
        err = answers[-2]
        require(err.get("isError") and "INVALID_ARGUMENT" in str(err), "Validation check failed.")
        require(answers[-1]["structuredContent"].get("trial") and Path(env["FVLT_JEPA_DB"]).is_file(),
                "Temporary discovery check failed.")
    print(f"PASS. {len(files)} files checked. All 44 tools listed, 17 challenges opened,")
    print("and a temporary JEPA record created and discarded. Optional proof engines were not tested.")

if __name__ == "__main__":
    try:
        main()
    except RuntimeError as e:
        sys.exit(str(e))
    except (KeyError, ValueError, OSError, subprocess.SubprocessError):
        sys.exit("Setup check failed. Verify the full archive, write access to a temporary directory and client dependencies.")

