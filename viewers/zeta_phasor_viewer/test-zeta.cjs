// tests for zeta-core.js v0.2 against mpmath (reference_zeta.json) and internal identities
const C = require("./zeta-core.js"), ref = require("./reference_zeta.json");
// error relative to max(|b|, 1): absolute near zeros (where |zeta| ~ 1e-7 makes a relative error meaningless)
const rel = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]) / Math.max(1, Math.hypot(b[0], b[1]));
let w = { zetaRel: 0, chiRel: 0, chiModHalf: 0, spiralEnd: 0, twinsGap: 0, etaRoute: 0, mirror: 0 };
for (const p of ref.points) {
  w.zetaRel = Math.max(w.zetaRel, rel(C.zeta(p.sigma, p.t), p.zeta));
  w.chiRel = Math.max(w.chiRel, rel(C.chi(p.sigma, p.t), p.chi));
  const sp = C.emSpiral(p.sigma, p.t, 100);
  w.spiralEnd = Math.max(w.spiralEnd, rel([sp.xs[sp.N], sp.ys[sp.N]], p.zeta));
  const tw = C.rsTwins(p.sigma, p.t), M = tw.M;
  const gap = [tw.A.xs[M] + tw.R[0] - tw.mB.xs[M], tw.A.ys[M] + tw.R[1] - tw.mB.ys[M]];
  w.twinsGap = Math.max(w.twinsGap, rel(gap, p.zeta));
  if (p.sigma === 0.5) {
    w.chiModHalf = Math.max(w.chiModHalf, Math.abs(Math.hypot(...C.chi(0.5, p.t)) - 1));
    w.etaRoute = Math.max(w.etaRoute, rel(C.zetaHalf(p.t), p.zeta));
    // on the line -B is the mirror of A: -B_n = -chi * conj(A_n) for every partial sum
    for (let n = 1; n <= M; n++) {
      const c = tw.chi, a = [tw.A.xs[n], -tw.A.ys[n]], m = [-(c[0] * a[0] - c[1] * a[1]), -(c[0] * a[1] + c[1] * a[0])];
      w.mirror = Math.max(w.mirror, Math.hypot(m[0] - tw.mB.xs[n], m[1] - tw.mB.ys[n]));
    }
  }
}
// the gap closes at zeros: |zeta| at the zeros found by the v0.1 search
const zs = C.zeros(100); let atZeros = 0;
for (const g of zs) atZeros = Math.max(atZeros, Math.hypot(...C.zeta(0.5, g)));
w.absZetaAtZeros = atZeros;
console.log(JSON.stringify(w, null, 1));
const ok = w.zetaRel < 1e-9 && w.chiRel < 1e-9 && w.spiralEnd < 1e-9 && w.twinsGap < 1e-9 && w.chiModHalf < 1e-12 && w.etaRoute < 1e-8 && w.mirror < 1e-12 && atZeros < 1e-8;
console.log(ok ? "PASS" : "FAIL"); process.exit(ok ? 0 : 1);
