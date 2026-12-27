# Latest viewers

The latest build of each viewer type in `s6_atom/VIEWERS_LATEST/` on Neo, copied on 2026-11-25 at saphir's request. There are 31 types. Older versions stay on Neo.

How the latest was chosen: by the version number in each file name, highest per type. The index on Neo marks some older builds as "latest" (for example rosette picker v0.2.8); the files themselves are newer, and the newest file wins here. Two frozen reference copies are left out: the atom viewer wl2 (superseded by wl26) and raven v0.5.2 (superseded by v0.5.3).

Every page is a single HTML file; open it in a browser. Support files:
- `vendor/` holds React for the Mandelbrot viewer, and three.js r128 with OrbitControls for the Pen Sketchbook.
- `rule30_center_*.bin` hold the Rule 30 centre column for the rosette picker.
- `annotator_examples/` belongs to the Wacom annotator.

| Viewer | File | Versions on Neo | SHA-256 |
|---|---|---|---|
| [Atom Viewer · Two trails on 900](https://hypatiaa.github.io/FVLT/viewers_latest/atom_four_views_v0_6.html?walk=4,5,0) · Follow both prime orders across four views. | [Offline HTML](atom_four_views_v0_6.html) | 0.6 | `3efdbd22eaa4…` |
| [Atom Viewer · Choose your walk](https://hypatiaa.github.io/FVLT/viewers_latest/atom_four_views_v0_5.html?walk=0) · Choose an atom with the numbered buttons. Playback stays on your selection. | [Offline HTML](atom_four_views_v0_5.html) | 0.5 | `48b7a3b9269e…` |
| [Guided Atom Viewer](https://hypatiaa.github.io/FVLT/viewers_latest/atom_four_views_v0_4.html?walk=0) · Follow 12, 720 and 720720, then compare prime orders in 30, 900 and 30030. | [Offline HTML](atom_four_views_v0_4.html) | 0.4 | `bfded9f9f9b7…` |
| [Atom Viewer · Four views](https://hypatiaa.github.io/FVLT/viewers_latest/atom_four_views_v0_3.html) · Prime strands, p-adic trees, CRT cells and additive spectrum. Select Doily walk to explore the Ω layers of 720720. | [Offline HTML](atom_four_views_v0_3.html) | 0.3 | `df4cf2aaa03c…` |
| Divisor comb on the Riemann sphere (phone layout) | [`1-divisor-comb-riemann-phone-2-.html`](1-divisor-comb-riemann-phone-2-.html) | 1 | `061a998edc55…` |
| Collapse hierarchy (FVLT) | [`CollapseHierarchyFVLT_v11.21.3.html`](CollapseHierarchyFVLT_v11.21.3.html) | 1 | `0944373afb67…` |
| FVLT Explorer, walk build | [`FVLT_Explorer_v2_3_1walk (1).html`](FVLT_Explorer_v2_3_1walk%20%281%29.html) | 1 | `08ac40ffdb0b…` |
| Cayley horocycle disk | [`cayley_horocycle_disk_v0_1.html`](cayley_horocycle_disk_v0_1.html) | 1 | `1a7be71518f5…` |
| Divisor cancellation viewer (with the Transition tab) | [`divisor_cancellation_viewer_v0_2.html`](divisor_cancellation_viewer_v0_2.html) | 3 | `1ad1c8e97211…` |
| Farey helix family | [`farey_helix_family_v3.html`](farey_helix_family_v3.html) | 2 | `49c1ac19b8e2…` |
| Farey helix family, super variant | [`farey_helix_family_super_v3.html`](farey_helix_family_super_v3.html) | 1 | `49c1ac19b8e2…` |
| Farey horocycle disk | [`farey_horocycle_disk_v0_4.html`](farey_horocycle_disk_v0_4.html) | 4 | `240ea126a840…` |
| Fourier viewer: comb-hopf (Fourier / Clifford / Hopf / Panels); unfinished | [`fourier_viewer_comb-hopf_v0_4_19.html`](fourier_viewer_comb-hopf_v0_4_19.html) | 20 | `08eb1f1d0bdd…` |
| Fraction link | [`fraction_link_v0_1.html`](fraction_link_v0_1.html) | 1 | `e151c73b135a…` |
| FVLT orbit viewer (Ford gaps, orbits, Farey pen) | [`fvlt_orbit_viewer_v0_3.html`](fvlt_orbit_viewer_v0_3.html) | 3 | `461142310aca…` |
| FVLT rosette automaton | [`fvlt_rosette_automaton_v0_1_3.html`](fvlt_rosette_automaton_v0_1_3.html) | 4 | `513d88652e5b…` |
| FVLT rosette picker (uses the two rule30_center_*.bin files) | [`fvlt_rosette_picker_v0_2_16.html`](fvlt_rosette_picker_v0_2_16.html) | 16 | `2e5d4cc4d5fc…` |
| GENESIS García · denominator band and Dirac nullity | [`genesis-garcia-.html`](genesis-garcia-.html) | 1 | `5ad2d154b4c7…` |
| Genesis: Garcia, per orbit | [`genesis-garcia-2_per-orbit.html`](genesis-garcia-2_per-orbit.html) | 1 | `21fa637e0a46…` |
| Genesis: Garcia sums | [`genesis-garcia_sums.html`](genesis-garcia_sums.html) | 1 | `3e0afceece44…` |
| Genesis: Ramanujan | [`genesis-ramanujan.html`](genesis-ramanujan.html) | 1 | `c7ffe8122fa7…` |
| Genesis: Fourier paths | [`genesis_fourier_paths_v0_2.html`](genesis_fourier_paths_v0_2.html) | 2 | `c05ebe76a22e…` |
| Atom viewer / helix atlas (doily witness), wl26 | [`helix_atlas_doily_witness_v27_patched_3_wl26.html`](helix_atlas_doily_witness_v27_patched_3_wl26.html) | 27 | `f8e4dee94a4a…` |
| Helix atlas wl26 phase replay | [`helix_atlas_wl26_phase_replay_v0_4.html`](helix_atlas_wl26_phase_replay_v0_4.html) | 4 | `e8889c05367d…` |
| Mandelbrot orbit viewer (loads React from ./vendor/, falls back to cdnjs) | [`mandelbrot_orbit_viewer_v0_1_1.html`](mandelbrot_orbit_viewer_v0_1_1.html) | 2 | `a6f3f6b8a883…` |
| Monodromy Fourier (single-page host build 26) | [`monodromy-fourier-v0-9-0-monodromy-26.html`](monodromy-fourier-v0-9-0-monodromy-26.html) | 1 | `8f0ffdcf89c9…` |
| Raven drawing viewer (cyclotomic phasors), reserve branch | [`raven_viewer_v0_5_3_reserve.html`](raven_viewer_v0_5_3_reserve.html) | 1 | `d9ba9841db99…` |
| Rule 30 curvature pen | [`rule30_curvature_pen_v0_3_5.html`](rule30_curvature_pen_v0_3_5.html) | 11 | `9ba70e796d21…` |
| Rule 30 polygon pen | [`rule30_polygon_pen_v0_2.html`](rule30_polygon_pen_v0_2.html) | 2 | `085e0a2854ad…` |
| Rule 30 spherical Fourier pen | [`rule30_spherical_fourier_pen_v0_1_7.html`](rule30_spherical_fourier_pen_v0_1_7.html) | 8 | `af432864ee58…` |
| Rule 30 squeezed-sphere pen | [`rule30_squeeze_sphere_pen_v0_1_15.html`](rule30_squeeze_sphere_pen_v0_1_15.html) | 16 | `66c764238607…` |
| Rule 30 triangle pen | [`rule30_triangle_pen_v0_4_1.html`](rule30_triangle_pen_v0_4_1.html) | 2 | `8765ed65e995…` |
| Supercharacters streaming (mobile) | [`supercharacters_streaming_v2_5_mobile_a.html`](supercharacters_streaming_v2_5_mobile_a.html) | 1 | `b8b5aa422eda…` |
| Wacom annotator (examples in annotator_examples/) | [`wacom_annotator_v0_6_6.html`](wacom_annotator_v0_6_6.html) | 1 | `390c081ae2bd…` |
| FVLT walk test viewer on Div(30030) | [`walk_div30030_v0_8_2.html`](walk_div30030_v0_8_2.html) | 1 | `c560dae88eb5…` |
| Pen Sketchbook: the FVLT pen in 3D. Gauss-sum pens end exactly √q out; Mertens pen; μ against \|μ\| sign test; helix-family frame in which the equal-weight comb is exactly the helix Γ_q. Loads three.js r128 from `vendor/` (works offline) | [`fvlt_pen_sketchbook_v0_2_1.html`](fvlt_pen_sketchbook_v0_2_1.html) | 1 (added 2026-11-26) | `0aae0c54862b…` |
| Pen Sketchbook v0.3: adds the Farey helix family Γ_1…Γ_N (saphir's half level: even orders have a bead at 1/2, odd orders' straddling chord is cut in half on the angle-π line) and the primitive-bead walk, which returns to the real axis at M(n) after each order because Σ primitive ζ_n^j = μ(n). Loads three.js r128 from `vendor/` (works offline) | [`fvlt_pen_sketchbook_v0_3.html`](fvlt_pen_sketchbook_v0_3.html) | 1 (added 2026-11-27) | `3aab4cd0c3ea…` |
| Pen Sketchbook v0.4: adds the Franel layer to the Farey helix frame. The primitive beads read by height are the Farey sequence; each fraction is drawn beside the stack displaced by δ_k = r_k − k/m, with Σ δ_k² computed as an exact rational (Franel: RH ⇔ Σ δ_k² = O(N^(−1+ε))). A second walk takes the same beads in Farey order and ends at the same M(N). Loads three.js r128 from `vendor/` (works offline) | [`fvlt_pen_sketchbook_v0_4.html`](fvlt_pen_sketchbook_v0_4.html) | 1 (added 2026-11-27) | `0656c280ea1c…` |
| Mertens pen on the factorial tower: ring c adds to μ(c) and lands at M(c); Wilson and Möbius readings per rung; clock wobble log lcm(1..c) − c; fixed views Tower, Front, Side, Top down. Added 2026-11-29, written for this repo (tests in `../viewers/mertens_pen/`) | [`mertens_pen_viewer_v0_2.html`](mertens_pen_viewer_v0_2.html) | 3 | `61ff60bcacb6…` |

**Changed from the originals.** `mandelbrot_orbit_viewer_v0_1_1.html` had two Tailscale host addresses in its list of library mirrors. They are replaced by same-length placeholders (`[ts-redact-4]`, `[ts-redact-5]`). Original SHA-256 `709359b43ff96d86372e5c5572c14eb6cf8c92ff074c4f2f182bbe7f070b1ba6`. Every other file is byte-identical to Neo.

**Check.** In this folder, run `sha256sum -c MANIFEST.sha256`.

Credit: saphir (@saphirbijoux), with the model seats named in each viewer's records.
