// energy-core.js v0.1 (2026-11-23): the exact side of the paper, for the zeta phasor viewer.
// M(n) Mertens, S_B(n) = sum_{k<=n, (k,B)=1} M(floor(n/k))/k, j(r) = prod_{p|r}(1 - p^-2),
// E_B(X) = sum_{r<=X, (r,B)=1} j(r) S_B(floor(X/r))^2   (Proposition 2.5 of the paper).
// Exact values use BigInt rationals; the curves use doubles and say so.
(function (root) {
  "use strict";
  function gcdN(a, b) { while (b) { [a, b] = [b, a % b]; } return a; }
  function gcdBig(a, b) { if (a < 0n) a = -a; if (b < 0n) b = -b; while (b) { [a, b] = [b, a % b]; } return a; }

  // smallest-prime-factor sieve, Möbius, Mertens up to X
  function tables(X) {
    const spf = new Int32Array(X + 1), mu = new Int8Array(X + 1), M = new Int32Array(X + 1);
    mu[1] = 1;
    for (let i = 2; i <= X; i++) if (!spf[i]) for (let j = i; j <= X; j += i) if (!spf[j]) spf[j] = i;
    for (let n = 2; n <= X; n++) { const p = spf[n], m = n / p; mu[n] = m % p === 0 ? 0 : -mu[m]; }
    for (let n = 1; n <= X; n++) M[n] = M[n - 1] + mu[n];
    return { spf, mu, M };
  }
  function primeFactors(n, spf) { const ps = []; while (n > 1) { const p = spf[n]; ps.push(p); while (n % p === 0) n /= p; } return ps; }

  // floating-point S_B(n) for all n <= X, via increments (g_B * mu)(n) = sum_{k|n,(k,B)=1} mu(n/k)/k
  function sFloat(X, B, T) {
    const inc = new Float64Array(X + 1);
    for (let k = 1; k <= X; k++) {
      if (gcdN(k, B) !== 1) continue;
      for (let n = k, q = 1; n <= X; n += k, q++) if (T.mu[q]) inc[n] += T.mu[q] / k;
    }
    const S = new Float64Array(X + 1);
    for (let n = 1; n <= X; n++) S[n] = S[n - 1] + inc[n];
    return S;
  }
  function jFloat(X, T) {
    const j = new Float64Array(X + 1); j[1] = 1;
    for (let r = 2; r <= X; r++) { let v = 1; for (const p of primeFactors(r, T.spf)) v *= 1 - 1 / (p * p); j[r] = v; }
    return j;
  }
  function energyFloat(x, B, S, j) {
    let e = 0;
    for (let r = 1; r <= x; r++) if (gcdN(r, B) === 1) { const s = S[Math.floor(x / r)]; e += j[r] * s * s; }
    return e;
  }

  // exact: returns BigInt numerators/denominators, reduced
  function exact(X, B) {
    const T = tables(X);
    let L = 1n, P = 1n;
    for (let p = 2; p <= X; p++) if (T.spf[p] === p) {
      P *= BigInt(p); let q = p; while (q * p <= X) q *= p; L *= BigInt(q);
    }
    const Lk = new Array(X + 1);
    for (let k = 1; k <= X; k++) if (gcdN(k, B) === 1) Lk[k] = L / BigInt(k);
    const inc = new Array(X + 1).fill(0n);
    for (let k = 1; k <= X; k++) {
      if (!Lk[k]) continue;
      for (let n = k, q = 1; n <= X; n += k, q++) {
        if (T.mu[q] === 1) inc[n] += Lk[k]; else if (T.mu[q] === -1) inc[n] -= Lk[k];
      }
    }
    const SL = new Array(X + 1); SL[0] = 0n;                     // S_B(n) * L, integers
    for (let n = 1; n <= X; n++) SL[n] = SL[n - 1] + inc[n];
    // E_B(X) * L^2 * P^2 = sum_r SL[X/r]^2 * prod_{p|r}(p^2-1) * (P/rad r)^2
    let num = 0n;
    for (let r = 1; r <= X; r++) {
      if (gcdN(r, B) !== 1) continue;
      const s = SL[Math.floor(X / r)];
      if (s === 0n) continue;
      let a = 1n, rad = 1n;
      for (const p of primeFactors(r, T.spf)) { const bp = BigInt(p); a *= bp * bp - 1n; rad *= bp; }
      const c = P / rad;
      num += s * s * a * c * c;
    }
    const den = L * L * P * P;
    const g = gcdBig(num, den);
    const gs = gcdBig(SL[X], L);
    // squeeze S_B(X)^2 <= E_B(X): the r = 1 term is SL[X]^2 * P^2 on the same denominator
    const squeeze = SL[X] * SL[X] * P * P <= num;
    return { M: T.M[X], S: [SL[X] / gs, L / gs], E: [num / g, den / g], squeeze };
  }

  // decimal string of a BigInt fraction to `sig` significant digits (exact rounding toward zero)
  function decimal(n, d, sig = 12) {
    if (n === 0n) return "0";
    const neg = (n < 0n) !== (d < 0n); if (n < 0n) n = -n; if (d < 0n) d = -d;
    const ip = n / d;
    let digits, exp;
    if (ip > 0n) { const s = ip.toString(); exp = s.length - 1; const scale = 10n ** BigInt(Math.max(0, sig - s.length)); digits = ((n * scale) / d).toString().slice(0, sig); }
    else { let k = 0; let m = n * 10n; while (m < d) { m *= 10n; k++; } exp = -(k + 1); digits = ((n * 10n ** BigInt(k + sig)) / d).toString().slice(0, sig); }
    const mant = digits[0] + (digits.length > 1 ? "." + digits.slice(1) : "");
    return (neg ? "−" : "") + (exp >= -4 && exp < sig ? Number(mant + "e" + exp).toPrecision(Math.min(sig, 15)).replace(/\.?0+$/, "") : mant + "e" + exp);
  }

  // D_{X,B} on the logarithmic slice z_p = p^{-it}: sum_{d<=X,(d,B)=1} M(floor(X/d)) d^{-it}
  function Dslice(X, B, t, T) {
    let x = 0, y = 0;
    for (let d = 1; d <= X; d++) {
      if (gcdN(d, B) !== 1) continue; const m = T.M[Math.floor(X / d)]; if (!m) continue;
      const ph = -t * Math.log(d); x += m * Math.cos(ph); y += m * Math.sin(ph);
    }
    return [x, y];
  }

  const api = { tables, sFloat, jFloat, energyFloat, exact, decimal, Dslice, gcdN };
  if (typeof module !== "undefined") module.exports = api; else root.EnergyCore = api;
})(this);
