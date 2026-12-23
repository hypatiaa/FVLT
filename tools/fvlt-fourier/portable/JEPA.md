# FVLT Fourier 0.24.1 · JEPA

* **41 · PairedFourier** compares pairs and symmetric triples using exact rational turns with positive-angle `exp(+2*pi*i*t)` phasors (opposite sign to the negative-sign forward DFT in FourierComb/DualFockCRT). Rendering is approximate.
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

The bound is 2,848 and the observed positive excess is 1,606. The separate signed sum is 1,112. For general experiments a curator supplies nonblank visible text and equal-length integer arrays target and baseline to mask, with metric `upper_bound` or `absolute_error_sum` (`cutoffs` trials also use `metric: "upper_bound"` with `target_quantity: "positive_excess"`). The researcher receives T and supplies values at predict. Keep the freeze receipt separately; `audit` withholds the freeze receipt until after `reveal`. For `upper_bound`, `formalize` checks coordinatewise `target ≤ prediction`; for `absolute_error_sum`, `formalize` checks prediction L1 error `≤` baseline L1 error (`Int.natAbs`). The generated Lean statement concerns the measured integers only and requires a compiler check.

## Isolated prediction mode and limits

Because `KnotPhase` is co-hosted on the same 43-tool MCP server, a single-session default server allows calling `KnotPhase(reveal)` before `JEPA(predict)` on `cutoffs` trials. For two-session evaluation, run the curator session normally (`mask`, `reveal`, `score`) and run the predictor session with `FVLT_JEPA_ISOLATED=1` in the server environment. In isolated mode all 43 tools remain listed, while `JEPA` `mask`/`reveal` and `KnotPhase` `reveal` return `ISOLATED_MODE` errors. **Limits:** `FVLT_JEPA_ISOLATED=1` blocks in-band target reveal calls inside that MCP process only; it does not prevent OS-level filesystem access to the SQLite ledger or out-of-band execution of `knot_phase.py` from source.

By default the process writes `jepa-v1.sqlite3` to the parent of this directory. Set `FVLT_JEPA_DB` to an explicit private writable file path per trust boundary (avoiding collisions when unpacking multiple editions in the same parent folder, and supporting read-only install directories). The local ledger contains the targets in clear text. Anyone with file access may inspect or replace them. Keep the database out of version control and avoid sensitive data. Use the same host for each step.
