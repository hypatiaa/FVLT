# Shared short-sum moments

Scout built and independently replayed `panelSharedMomentDisks`. It certifies all 92 true scaled moments with complex disk radius `1e−17`. The full proof checked 1,350 paired leaves, 1,349 balanced joins, and 184 exact rational midpoint comparisons. The axiom audit found `propext`, `Classical.choice`, and `Quot.sound`.

The short-sum proof uses one high-phase calculation per integer for both Riemann–Siegel centres. It certifies the 46 coefficients in the normalized offset variable for each centre. The scale for the offset is `7/25`. The direct centre is `19/20 + i·(12000701331193/4)` and the reflected centre is `1/20 + i·(12000701331193/4)`.

`PanelMomentPhase.lean` certifies five dyadic quantities per row, the scaled log and the four coordinates of the two terms. The latter carry a positive bias of two. `PanelMomentError.lean` propagates each row enclosure to any moment coordinate, with error at most `2^18/2^96`. At the full cutoff this allows at most `2.28636e−18` per coordinate. `PanelPackedLane.lean` and `PanelMomentBlocks.lean` certify the exact arithmetic used to aggregate those 46 powers. Each packed integer uses radix `2^4608`, large enough to prevent carries even after summing all rows. A fifth lane absorbs the positive bias when the four signed coordinates are recovered.

`PanelMomentDisks.lean` converts the complete packed result to 92 complex disks. `PanelMomentReferences.lean` compares the exact packed midpoints with the independent rational reference centres. Its acceptance bound is `1e−18` per coordinate. The joint complex bound from these checks is below `6.573e−18`, and the public interface rounds that up to `1e−17`. The public theorem is `panelSharedMomentDisks`.

## Scout replay

The pinned Lean is `leanprover/lean4:v4.35.0` from the v36 theorem-library environment. The two aligned 512-term pilot shards took 13.80 and 13.58 seconds including their separate audits, at peaks of 3,634,320 and 3,640,192 KiB RSS. Both pilots reported the standard axioms and independently passed target-module replay. A second pilot proved that all 368 packed midpoint coordinates were within `1e−22` of separately computed 192-bit Sage centres. This check used `decide +kernel`, compiled in 8.27 seconds, and independently replayed in 6.99 seconds. The full job started in the same directory with six workers and reused both committed leaves.

```bash
stage=/path/to/scout-stage/first_panel_moments_20261205.MGZDlM0p
panel=/path/to/scout-stage/first_panel_shared_replay_20261205.eSZI5IkN.compact
first=/path/to/scout-stage/first_sample_compact_bridge_20261205.ywENSUuV
legacy=/path/to/scout-stage/first_sample_contour_20261205.6XEjl6VR/olean
library="$HOME/rule30_theorem_library/v36"
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
cd "$stage"
python3 build-panel-moments.py --lean "$bin/lean" --imports "$first" \
  --extra-import "$legacy" --mathlib-root "$library" --out "$stage" --block-size 512 --jobs 8

export PATH="$bin:$PATH"
export LEAN_PATH="$stage:$panel:$first:$legacy:$(find "$library/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:' | sed 's/:$//')"
lean -j1 -o PanelMomentDisks.olean PanelMomentDisks.lean
lean -j1 -o PanelMomentReferences.olean PanelMomentReferences.lean
lean -j1 -o PanelSharedMomentDisks.olean PanelSharedMomentDisks.lean
for module in PanelMoment000001To691009 AuditPanelMoment000001To691009 PanelSharedMomentDisks; do
  lean -j1 --run ReplayCompactTarget.lean "$module"
done
```

The full job started under PID 3187520 and resumed at eight workers under PID 3190076 with all 123 committed leaves preserved. A balanced join of the first two 512-term shards and a separate public payload export both independently replayed. The export pilot established the public-import requirement for the final wrapper. The driver resumed under PID 3198247 with this wrapper fix and preserved all 934 committed artifacts.

The checked shard proof bodies occupy 24 GiB on Scout. The local `replay` directory contains the complete progress and build logs, the driver’s source fingerprint, the exact generated root join and audit sources, and the final theorem and replay receipt. The compact final public interface is 9.9 KiB. Its SHA-256 is `dc7857ebf34c6236ccbc593046036ef09191e63c485deeac9800c9cefa679919`. The exact compiled source SHA-256 is `d21b0bd5d9119ae7a8c0f81b29ffbd433c27624e3695862c7357b622a9526f5e`.

The final target-module replay took 3.30 seconds at 2,907,660 KiB peak RSS. The complete root join and root audit also passed independent target-module replay. All three receipts are in `replay/finish-panel-moments.log`.
