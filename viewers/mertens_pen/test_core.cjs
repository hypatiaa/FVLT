// test_core.cjs: runs the viewer's own math core (cut from the HTML between the markers) under node
// and checks it against independent integer code written here. Usage: node test_core.cjs
const fs = require("fs"), path = require("path");
const html = fs.readFileSync(path.join(__dirname, (process.argv[2] || "mertens_pen_viewer_v0_1_1.html")), "utf8");
const a = html.indexOf("/* MATH-CORE-BEGIN"), b = html.indexOf("/* MATH-CORE-END */");
if (a < 0 || b < 0) throw new Error("core markers not found");
const core = new Function(html.slice(a, b) + "; return { buildTower, mobius, wilsonSign, isPrime };")();

// independent reference: Moebius by a sieve, Wilson by BigInt product, lcm and factorial by BigInt
const N = 200;
const mu = new Array(N + 1).fill(1), comp = new Array(N + 1).fill(false);
for (let p = 2; p <= N; p++) {
  if (comp[p]) continue;
  for (let m = p; m <= N; m += p) { if (m > p) comp[m] = true; mu[m] = -mu[m]; }
  for (let m = p * p; m <= N; m += p * p) mu[m] = 0;
}
const g = (x, y) => { while (y) { [x, y] = [y, x % y]; } return x; };
const T = core.buildTower(N);
let fail = 0, M = 0, L = 1n, F = 1n;
const check = (ok, msg) => { if (!ok) { fail++; if (fail < 12) console.log("FAIL", msg); } };
for (let c = 1; c <= N; c++) {
  const r = T.rings[c];
  M += mu[c]; F *= BigInt(c);
  let l = L; { let x = l, y = BigInt(c); while (y) { [x, y] = [y, x % y]; } L = l * BigInt(c) / x; }
  let phi = 0, prod = 1n;
  for (let t = 1; t <= c; t++) if (g(t, c) === 1) { phi++; prod = prod * BigInt(t) % BigInt(c); }
  const w = c === 1 ? 1 : (prod === BigInt(c - 1) ? -1 : (prod === 1n ? 1 : null));
  check(r.mu === mu[c], "mu " + c);
  check(r.M === M, "M " + c);
  check(r.phi === phi && r.pts.length === phi + 1, "phi " + c);
  check(r.w === w, "wilson " + c + " got " + r.w + " want " + w);
  check(r.prime === (!comp[c] && c > 1), "prime " + c);
  check(r.L === L, "lcm " + c);
  check(r.F === F, "factorial " + c);
  // ring starts at M(c-1), ends (before snapping) within float error of M(c): recompute the end from the points
  const end = r.pts[r.pts.length - 1];
  check(Math.hypot(end[0] - M, end[1]) < 1e-9, "landing " + c);
  check(Math.hypot(r.pts[0][0] - (M - mu[c]), r.pts[0][1]) === 0, "start " + c);
  check(Math.abs(r.wob - (Math.log(Number(L)) - c)) < 1e-6 || L > 2n ** 1000n, "wobble " + c);
}
console.log("rungs checked:", N, "failures:", fail);
console.log("M(30) =", T.rings[30].M, " M(100) =", T.rings[100].M, " M(200) =", T.rings[200].M);
console.log("lcm(1..30) =", T.rings[30].L.toString(), " largest landing gap before snapping:", T.worst);
process.exit(fail ? 1 : 0);
