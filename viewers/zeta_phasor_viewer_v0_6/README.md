# Zeta Phasor Viewer (`v0.6`)

Prepared for `saphir`. Built from `viewer.template.html`, `zeta-core.js`, `energy-core.js`, and exact `mpmath` reference fixtures.
Adds the default side-by-side `ζ twins + ζ spiral` mode matching `zeta_twins_and_spiral_side_by_side_v0_4_1.mp4`, the simultaneous `off-line σ` comparison panel (`0.3` default), and the `log |ζ(σ+it)|` arches strip.

- **Live GitHub Pages (`v0.6`):** https://hypatiaa.github.io/FVLT/viewers_latest/zeta_phasor_viewer_v0_6.html
- **Live GitHub Pages (`latest`):** https://hypatiaa.github.io/FVLT/viewers_latest/zeta_phasor_viewer.html
- **Preserved `v0.5`:** https://hypatiaa.github.io/FVLT/viewers_latest/zeta_phasor_viewer_v0_5.html
- **Compiled viewer (`zeta_phasor_viewer.html`):** `61,951` bytes, SHA-256 `820b443a9a24ebb280ce4c35b47691f3b7378391d9b7c9960c35057769b57de7`

## Build and Verification

```bash
python build.py
node test-core.cjs
node test-energy.cjs
node test-zeta.cjs
```
