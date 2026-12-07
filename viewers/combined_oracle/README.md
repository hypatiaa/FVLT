# FVLT Combined Formula Instrument v0.1

Standalone viewer built on 4 December 2026 in a separate project folder. Open `index.html` directly in a browser. It has no network or build dependency and supports `0 ≤ N ≤ 512` at `q = 8` and `q = 21`.

## Vernier pens

**Play pens** advances the selected branches on one clock across the flat plot, stereographic Clifford torus, and Hopf sphere. The default odd comb uses `c = −1,0,+1`. The mirrored pair and each single branch are also selectable. The center branch has second winding zero and follows a carrier longitude. The clock draws a common reduced traversal. The readout gives both the drawn winding and the unreduced arithmetic winding. The winding pair uses `(Q t₁, −c t₂)` from kernel v3.5.0 II.23.9. The odd offset convention and projection coordinates follow `VIEWERS_LATEST/fourier_viewer_comb-hopf_v0_4_19.html`. The three-branch display is an instrument view.

The default flat plot pairs the normalized real parts of the two mirrored quotients. The flat-view selector also shows the affine quotient itself or an XZ shadow of the stereographic lift. **Place pens at s = k** synchronizes the geometry with the currently selected Farey row as a display control. Changing the geometric shell, windings, camera angle, or radius leaves the arithmetic calculation independent.

Each pen view has its own camera. Choose **Pan** or **Rotate** for dragging. Shift-drag swaps modes. Pinch or scroll to zoom around the gesture, or use the buttons below the graphic. With a graphic focused, arrows pan, Shift+arrows rotate, +/− zoom, and Home resets its camera.

**Carrier β** follows the Fourier viewer's transverse foliation. At `β=0` the zero tooth follows its original longitude. Selecting another `β/π=k/120` moves the green carrier pen to a translated longitude in the display. The torus also shows the antipodal companion at `β+π`. Use `s` to move along the selected longitude and `ρ` to select the Clifford leaf.

## Scope

The instrument joins the verified finite formulas at their actual common domain:

- literal positive Farey rank discrepancy over unit anchors;
- Mertens-weighted floor rows grouped by `g = gcd(k,q)`;
- normalized multiplicative-character coefficients, with the selected row traced through the deflated residue coefficient and signed Mertens twist;
- conductor support and sector interference;
- the `N=40, q=8, χ₄` exact fixture (`1/4`, `-1`, combined `9/16`, separate `17/16`, cross term `-1/2`);
- the opposite-sign `N=84, q=8, χ₄` fixture (cross term `+1/4`);
- the all-cutoff `q=21`, sector pair `(1,7)` odd-character cancellation from equal fibre moments (`63 = 63`).

The anchor ledger, modulo-8 energy cards, fibre moments, and shared pair's total odd cross term use integer arithmetic with rational output. General complex character coefficients and plots use floating point. The proof declarations and replay records are in the two December source packages. The uniform FAR-25 aggregate cancellation bound remains open.

The companion additive panel uses `SuperclassConductorBridge.lean` to project a single additive tone onto its Ramanujan line and report the exact energy and dimension loss. The main multiplicative panel works on unit-group characters. The historic October Combined B/C/D handoff covers a separate Basel host with reciprocal, shell prime-count, and tooth-contact panels.

## Checks

Run:

```powershell
node verify.mjs
```

The checks execute the embedded script and event handlers with a simulated DOM and stubbed canvas. They also inspect the mobile CSS breakpoint. Both source-package Python checks passed, including 4,630 exact shared-level pair comparisons. Desktop and mobile browser rendering remain unverified. The Playwright CLI bootstrap stalled, and the in-app browser could neither reach the loopback server nor open the local file URL.
