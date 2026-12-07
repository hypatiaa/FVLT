const C = require("./zeta-core.js"), ref = require("./reference_mpmath.json");
let worst = { eta: 0, Z: 0, theta: 0, imZ: 0 };
for (const p of ref.points) {
  const e = C.eta(p.t), z = C.hardyZ(p.t);
  worst.eta = Math.max(worst.eta, Math.hypot(e[0] - p.eta[0], e[1] - p.eta[1]));
  worst.Z = Math.max(worst.Z, Math.abs(z[0] - p.Z));
  worst.imZ = Math.max(worst.imZ, Math.abs(z[1]));
  const d = Math.abs(C.theta(p.t) - p.theta);
  worst.theta = Math.max(worst.theta, Math.min(d, Math.abs(d - 2 * Math.PI * Math.round(d / (2 * Math.PI)))));
}
const zs = C.zeros(200);
const dz = Math.max(...ref.zeros.map((g, i) => Math.abs(g - zs[i])));
console.log(JSON.stringify({ worst, zerosFound: zs.length, zerosRef: ref.zeros.length, maxZeroDiff: dz }, null, 1));
const ok = worst.eta < 1e-9 && worst.Z < 1e-8 && worst.imZ < 1e-8 && zs.length === ref.zeros.length && dz < 1e-8;
console.log(ok ? "PASS" : "FAIL"); process.exit(ok ? 0 : 1);
