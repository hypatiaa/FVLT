# FVLT Fourier · 43 tools

[Download either stable v0.24.0 ZIP](https://github.com/hypatiaa/FVLT/releases/tag/fvlt-fourier-v0.24.0) and launch the top-level mcp_server.py. All 43 tools are included. For a source checkout see [portable](../portable). Run `python -B -X utf8 test_jepa.py` here for temporary trials. [Lean sources and measurements](../../../Lean/projects/phase-jepa)

* **41 · PairedFourier** compares pairs and symmetric triples using exact rational turns. Rendering is approximate.
* **42 · KnotPhase** predicts positive row excess from a median split, with magnitude, shuffled-sign and positive controls.
* **43 · JEPA** keeps predictions separate from later observations. This is a JEPA-inspired mathematical experiment protocol without model training.

## A first experiment

Call JEPA with each argument object in order. Replace T with the returned trial ID and H with the receipt from freeze.

```json
{"operation":"mask","cutoffs":[1418]}
{"operation":"observe","trial":"T"}
{"operation":"predict","trial":"T","method":"median split","assumptions":"integer signed weights"}
{"operation":"freeze","trial":"T"}
{"operation":"reveal","trial":"T","commitment":"H"}
{"operation":"score","trial":"T"}
{"operation":"formalize","trial":"T"}
{"operation":"audit","trial":"T"}
```

The bound is 2,848 and the observed positive excess is 1,606. The separate signed sum is 1,112. For general experiments a curator supplies visible text and equal-length integer arrays target and baseline to mask, with metric upper_bound or absolute_error_sum. The researcher receives T and supplies values at predict. Keep the freeze receipt separately. The generated Lean statement concerns the measured integers only and requires a compiler check.

The process writes jepa-v1.sqlite3 to the parent of this directory. Use a private writable checkout per trust boundary. The local ledger contains the targets in clear text. Anyone with file access may inspect or replace them. Keep the database out of version control and avoid sensitive data. Use the same host for each step.

[Definition fidelity before freezing](../definition-fidelity/) adds a separate checked protocol for JEPA and Comparator.
