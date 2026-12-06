# Sample 8 finite certificate

Scout compiled `sample8Box_certified : FVLT.PhaseAwarePanels.FirstPanel.Sample8.actualBox` and independently replayed its exact proof. The axiom audit reported `propext`, `Classical.choice`, and `Quot.sound`. All 1,350 paired leaves and all 1,349 balanced joins compiled, covering 691,008 terms in each short sum. The compact root join, paired disk theorem, and final box each passed target-module kernel replay.

The original box in `DIRECT_MOBIUS_BAND_20261205/first-phase-panel-boxes.json` has real endpoints `[7077474942,7077474943]/10^10` and imaginary endpoints `[758678463,758678464]/10^10`. The source of the ordinate is `FirstPanel.samplePoint 8`. Its angle is `4π/9`. `Sample8Order.lean` proves that its real part is below one and that all eight earlier samples have real part above one. The Nucleus 128-bit Sage readback gives real center `0.707747494298363284785` and imaginary center `0.075867846343173776164`. The tightest side is the upper real endpoint, about `1.637e−12` away.

`Sample8Anchor.lean` gives a rational complex anchor within `2e−48` of the exact ordinate, a transfer error of at most `1e−18` for the principal-character value, and the exact two-sum Riemann–Siegel formula with both contour integrals and length 691,008. The value transfer uses an unconditional Cauchy estimate. `Sample8Euler.lean` and `Sample8ChiNumeric.lean` certify the corresponding Euler factor and χ multiplier. `Sample8Endpoint.lean` bounds each contour-to-grid error by `8e−18`. The verified direct and reflected grid disks in `Sample8DirectGrid.lean` and `Sample8ReflectedGrid.lean` each have radius `3e−14`.

`Sample8Compose.lean` propagates the four finite disks to a radius of `4e−13` for the anchored principal-character value, then proves the original box by the transfer theorem. `Sample8ShortSum.lean` uses one phase for both terms and the common amplitude `exp((1−σ) log n)`, divided by `n` in the direct term and inverted in the reflected term. The certified paired sums each have disk radius `1e−13`.

## Replay

The original Scout source directory is `/path/to/scout-stage/first_panel_sample8_20261205.qEAt40Fx`. The pinned toolchain is Lean 4.35.0 in the v36 theorem-library environment. Each Lean process runs with `-j1`. The inputs and outputs below are separate directories. In the replay job, the runner detects and reuses completed shards with the same source hash and precision.

Run the sample-0 and sample-8 paired audits in separate Lean environments. They use the same generated module names and paired declaration names. Importing both proof archives into one environment requires distinct generated names or a shared evaluator.

```bash
src=/path/to/scout-stage/first_panel_sample8_20261205.qEAt40Fx
paired="$src/shortsum-full"
compact="$src.compact"
first_compact=/path/to/scout-stage/first_sample_compact_bridge_20261205.ywENSUuV
first_legacy=/path/to/scout-stage/first_sample_contour_20261205.6XEjl6VR/olean
library="$HOME/rule30_theorem_library/v36"
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"

cd "$paired"
python3 build-sample8-shortsum.py --lean "$bin/lean" --imports "$first_compact" \
  --extra-import "$first_legacy" --mathlib-root "$library" --out "$paired" \
  --block-size 512 --precision 10000000000000000000000 --jobs 6
```

The Scout run started with three workers under PID 3162757. It resumed with six workers under PID 3165684 and retained all 127 leaves and the pilot join that were committed at the restart. Its continued output is in `shortsum-full/full-run.log`, and `shortsum-full/paired-progress.log` records the number of committed leaves and joins. The finalizer compares all four component intervals with fixed rational centers before releasing the paired disks. The negative reflected center was checked separately in `Sample8FinalizerPilot.lean`.

The compact assembly uses the earlier shared staging runner with one change to include `Sample8` local meta imports. This keeps the large proof bodies on Scout and allows the final module to load only their exported theorem statements.

```bash
cd "$src"
sed 's/"FirstSample", "Enclosure"/"FirstSample", "Sample8", "Enclosure"/' \
  build-first-sample-compact-bridge.py > build-sample8-compact-bridge.py
python3 build-sample8-compact-bridge.py --lean "$bin/lean" --mathlib-root "$library" \
  --sources "$src" --imports "$paired" --imports "$first_compact" --imports "$first_legacy" \
  --out "$compact" --allow Sample8ShortSum --allow AuditShortSum000001To691009 Sample8Final

export PATH="$bin:$PATH"
export LEAN_PATH="$compact:$paired:$first_compact:$first_legacy:$(find "$library/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:' | sed 's/:$//')"
for target in ShortSum000001To691009 AuditShortSum000001To691009 Sample8Final; do
  "$bin/lean" -j1 --run ReplayCompactTarget.lean "$target"
done
```

The shared staging runner and replay tool come from `DIRECT_MOBIUS_BAND_20261205/build-first-sample-compact-bridge.py` and `DIRECT_MOBIUS_BAND_20261205/compact-replay/ReplayCompactTarget.lean`. Scout independently replayed the compact anchor, Euler factor, χ analytic model and numeric certificate, both grid disks, composition, compact bridge, and exact box.

`finish-sample8-scout.sh` runs this finishing stage and records the replay time, memory, and hashes. The completed watcher receipt is `replay/finish-sample8.log`. It records 2.18 seconds and 2,836,452 KiB peak RSS for the exact final box replay. The final compact source hash is `f720162a8a8938c61f2f3b00bc80fe374b9267eb0229a94abf28c940bb2e6054`. The final public and private `.olean` hashes are `376c90ad3fb3b330f578175c74158976b672aa2441d0d7dc140c5843853afa5b` and `eecdaba5a2250f61f0dd07bd9e99bd2ce71d50e6bc63d60e7dc58c5f64853351`.

The generated paired archive occupies 21 GiB on Scout. The local `replay` directory contains the progress log, build output, exact compact final source, the last join and audit sources, and the runner fingerprint. Rerun the paired driver to regenerate the archive.
