# FVLT Fourier 0.28.0

[Combined Fourier Instrument](COMBINED.md) · [OrbitGuard](ORBIT_GUARD.md) · [Typed JEPA](TYPED.md)

[Rule 30 ternary derivative pen](RULE30.md) · [Open the viewer](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/rule30.html)

[Signed tools and proof accounting](SIGNED_TOOLS.md) · Version 0.28.0 includes all three signed tools in both distributions.

## Start locally

The MCP and Hermes archives each expose 50 tools. The Hermes archive includes its profile example and skill. The core server uses Python 3.11 or newer and NumPy. No FVLT account, remote computer or SSH setup is required.

Compare the release ZIP digest to the accompanying checksum. Extract the whole archive into a new writable folder. From inside the extracted folder run the commands for your operating system.

### Linux or macOS

```sh
python3 -m venv ../fvlt-env
../fvlt-env/bin/python -m pip install -r requirements.txt
../fvlt-env/bin/python -B check_install.py
```

### Windows PowerShell

```powershell
py -3 -m venv ..\fvlt-env
..\fvlt-env\Scripts\python.exe -m pip install -r requirements.txt
..\fvlt-env\Scripts\python.exe -B check_install.py
```

The check verifies every packaged file and starts the local server in a temporary profile. It compares the live catalog with catalog.json, reads all 17 challenges, probes validation and creates a disposable discovery record. It needs neither Lean nor Sage. It does not run every mathematical operation.

Merge the entry in [mcp.example.json](mcp.example.json) into your client settings. Replace both placeholders with absolute paths to the virtual environment's Python and the extracted mcp_server.py. The client runs this program over standard input and output. Starting it in a terminal without a client will wait for requests. Use forward slashes in Windows JSON paths or double each backslash.

For Hermes, merge the entry from hermes.example.yaml into the profile's existing mcp_servers map. Optionally copy skills/fvlt-fourier into your profile's skills folder. Reload the profile, then check tools/list for Comparator and JEPA.

## Before real research

Set environment variables in the client that launches the server. Give each trust boundary its own private writable locations. Never share live ledgers, receipts or a prepared installation.

| Setting | Purpose |
| --- | --- |
| FVLT_JEPA_DB | Private SQLite file. The default is jepa-v1.sqlite3 in the parent of the installation. Targets are stored in plain text. |
| FVLT_COMPARATOR_DIR | Private folder for proof receipts. The default is ~/.fvlt-comparator. Keep freeze and check on the same receipt store. |
| FVLT_JEPA_ISOLATED | Set to 1 on a predictor to disable mask and reveal operations. This is a procedural safeguard. Filesystem access requires separate controls. |

Use the [JEPA guide](JEPA.md) for a discovery trial, definition checks and Comparator's restricted proof grammar. Comparator list, show and fidelity work without Lean. Freeze and check require Lean 4.35.0 installed through elan. For the two cubic challenges, first build Mathlib with that version and run prepare_frontier.py under lake env as described in the guide. Separate compilation and replay are necessary for a proof split across multiple files. Finish ongoing trials with the version that created them.

SageBatch is a separate, optional server. On Linux, use a Python environment that can import sage.all. Launch `python -B /absolute/path/to/sage_batch.py` with that interpreter. This tool can execute arbitrary Python with your operating system permissions. Expose it only to trusted callers. The default server does not start it.

## Additional capabilities



See [SageBatch setup and tests](SAGE_BATCH.md).

Node.js 18+ on PATH supports shell and rank computations. The policy 3 fresh C++ computation needs a compatible compiler. DirichletLFunction needs SageMath with PARI. Set FVLT_SAGE_PYTHON to a Sage interpreter or provide sage on PATH. An existing user-configured Sage SSH alias may also be used by that tool. The archives include no credentials.

StageReplay verify and DagExport verify check saved source hashes, graph integrity, module digests, and axiom sets. See RELEASE.md for the evidence scope. FormulaAudit emit_lean writes a new temporary regression. For optional external Stage jobs, set FVLT_ALLOW_STAGE_RUNNER=1 and FVLT_STAGE_RUNNER to an absolute executable path in the server environment. The executable receives JSON on stdin with operation (replay or export), source_dir and archive_sha256. It must return a JSON object with that same archive_sha256 and its report on stdout within 3400 seconds. Configure your own runner for a remote host and set a 3600 second client timeout. External reports are runner-supplied. No remote runner is bundled.

See CRYSTAL_ROUTING.md and VERNIER_CROSS_SPECTRUM.md for exact examples. Check SHA256SUMS inside the extracted folder before use.
