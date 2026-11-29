# Mertens pen viewer: checks

The viewer is `viewers_latest/mertens_pen_viewer_v0_1_1.html` (sha256 `cf38cf5443cb68c23b5ce24f854999819001b1160043a215b023bcabc07ceed5`). It is one HTML file with no outside dependencies.

Pen rule: for each rung c the pen takes one unit step e(a/c) for every a in 1..c coprime to c. The steps of ring c add up to the Ramanujan sum c_c(1) = mu(c), so after ring c the pen stands at the Mertens value M(c). Rings are stacked by rung. The table under the picture gives, for the current rung, phi(c), mu(c), the product of the units mod c as +1 or -1 (Wilson; Gauss for composite c), M(c), lcm(1..c), log lcm(1..c) - c, and c!.

Exact (integers): phi, mu, M, the Wilson sign, lcm, factorial. Float (drawing only): ring positions, sqrt(c), the logarithm.

## Checks

- `node test_core.cjs ../../viewers_latest/mertens_pen_viewer_v0_1_1.html` cuts the viewer's own math core out of the HTML, runs it under node and compares it with independently written integer code on rungs 1 to 200. Result on 2026-11-29: 200 rungs, 0 failures; M(30) = -3, M(100) = 1, M(200) = -8.
- `node browser_check.cjs ../../viewers_latest/mertens_pen_viewer_v0_1_1.html` drives the page in headless Chromium at phone and desktop size (27 checks: readouts, stepping, tower height, drag, reset, Play, white canvas, no sideways scroll, no page errors). It needs the `playwright` package; the script looks for it in `../node_modules`, so adjust that path. Result on 2026-11-29: all passed.

Not tested: two-finger pinch zoom, Save PNG, slow spin.

The dashed sqrt(c) curves are a scale, not a bound. The viewer is a picture of exact arithmetic for small rungs and proves nothing about the Riemann hypothesis.

Credit: idea and factorial-tower layout by saphir (@saphirbijoux); written by Claude Fable 5.2 (skeleton seat). Apache-2.0.
