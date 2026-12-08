const E = require("./energy-core.js"), ref = require("./reference_energy.json");
let ok = true;
for (const c of ref) {
  const t0 = Date.now(), r = E.exact(c.X, c.B), ms = Date.now() - t0;
  const same = r.M === c.M && r.S[0].toString() === c.S[0] && r.S[1].toString() === c.S[1]
    && r.E[0].toString() === c.E[0] && r.E[1].toString() === c.E[1];
  const T = E.tables(c.X), S = E.sFloat(c.X, c.B, T), j = E.jFloat(c.X, T);
  const ef = E.energyFloat(c.X, c.B, S, j), rel = Math.abs(ef - c.E_float) / Math.max(1e-300, Math.abs(c.E_float));
  const dec = E.decimal(r.E[0], r.E[1]);
  ok = ok && same && r.squeeze && rel < 1e-10;
  console.log(`B=${c.B} X=${c.X} exact ${same ? "match" : "MISMATCH"} squeeze ${r.squeeze} E≈${dec} denDigits=${r.E[1].toString().length} floatRel=${rel.toExponential(1)} ${ms}ms`);
}
const t0 = Date.now(); E.exact(3000, 6); console.log("exact X=3000 B=6:", Date.now() - t0, "ms");
console.log(ok ? "PASS" : "FAIL"); process.exit(ok ? 0 : 1);
