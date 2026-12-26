# FVLT Fourier 0.25.3

[Structured JEPA, 17 challenges and optional SageBatch](JEPA.md)

Discovery mode lets you freeze before the answer exists. See the [JEPA guide](JEPA.md) for the evidence requirements.

Before freezing, run fidelity on JEPA or Comparator. Declare the intended definition at mask and the reading at predict. For WindCap.supp/v1 submit the actual probe_row for x = 62 and d = 7. Preserve failures. A matching declaration alone does not establish mathematical equivalence. Use the returned fidelity_receipt at freeze and retain the resulting commitment or frozen_receipt for reveal or check. Comparator requires Lean 4.35.0 installed through elan. Finish ongoing work in its original process and version. [Guide](JEPA.md)

Choose one archive per client. Both serve the 44 names in catalog.json over newline-delimited MCP stdio. The Hermes edition adds a worker skill and YAML configuration.

Both editions include PairedFourier, KnotPhase and JEPA. PairedFourier uses positive-angle `exp(+2*pi*i*t)` turn phasors (opposite sign to the negative-sign forward DFT used in FourierComb/DualFockCRT). See [JEPA.md](JEPA.md) for a worked trial and isolated prediction mode. By default JEPA writes `jepa-v1.sqlite3` beside the installation folder; set `FVLT_JEPA_DB` to a private writable path per installation or trust boundary (required if the parent directory is read-only or shared). Set `FVLT_JEPA_ISOLATED=1` on predictor sessions to disable `JEPA` `mask`/`reveal` and `KnotPhase` `reveal` on that server process while keeping all 44 tools listed. JEPA saves targets in clear text in its SQLite ledger—keep it private. See [LICENSE.txt](LICENSE.txt) and [NOTICE.txt](NOTICE.txt).

Extract the entire directory. Use Python 3.11 or newer in a virtual environment. Run python -m pip install -r requirements.txt and point the client to that interpreter and the absolute path of the top-level mcp_server.py. Merge the example entry into your client configuration, replacing both placeholders. Restart the connection and check tools/list. Run python -B mcp_server.py for a direct stdio connection.

For Hermes merge hermes.example.yaml under the active profile's mcp_servers key. Copy skills/fvlt-fourier into the profile's skills directory. Reload the profile and use tool_search for CrystalClip. The skill is optional.

Node.js 18+ on PATH supports shell and rank computations. The policy 3 fresh C++ computation needs a compatible compiler. DirichletLFunction needs SageMath with PARI. Set FVLT_SAGE_PYTHON to a Sage interpreter or provide sage on PATH. An existing user-configured Sage SSH alias may also be used by that tool. The archives include no credentials.

StageReplay verify and DagExport verify check saved source hashes, graph integrity, module digests, and axiom sets. See RELEASE.md for the evidence scope. FormulaAudit emit_lean writes a new temporary regression. For optional external Stage jobs, set FVLT_ALLOW_STAGE_RUNNER=1 and FVLT_STAGE_RUNNER to an absolute executable path in the server environment. The executable receives JSON on stdin with operation (replay or export), source_dir and archive_sha256. It must return a JSON object with that same archive_sha256 and its report on stdout within 3400 seconds. Configure your own runner for a remote host and set a 3600 second client timeout. External reports are runner-supplied. No remote runner is bundled.

See CRYSTAL_ROUTING.md and VERNIER_CROSS_SPECTRUM.md for exact examples. Check SHA256SUMS inside the extracted folder before use.
