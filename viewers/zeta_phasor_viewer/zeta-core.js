// zeta-core.js v0.2 (2026-11-24; v0.1 2026-11-23): numerics for the zeta phasor viewer.
// Plain floating point: this is a drawing instrument, not a certificate.
(function (root) {
  "use strict";
  const LN_PI = Math.log(Math.PI);

  // n^{-sigma - it} as [re, im]
  function term(n, sigma, t) {
    const a = Math.pow(n, -sigma), ph = -t * Math.log(n);
    return [a * Math.cos(ph), a * Math.sin(ph)];
  }

  // partial sums S_0 = 0, ..., S_N of sum c_n n^{-s}; alternating: c_n = (-1)^{n-1} (eta), else c_n = 1 (zeta)
  function chain(t, N, sigma, alternating) {
    const xs = new Float64Array(N + 1), ys = new Float64Array(N + 1);
    let x = 0, y = 0;
    for (let n = 1; n <= N; n++) {
      const [a, b] = term(n, sigma, t);
      const c = alternating && n % 2 === 0 ? -1 : 1;
      x += c * a; y += c * b; xs[n] = x; ys[n] = y;
    }
    return { xs, ys };
  }

  // eta(sigma + it) from the alternating partial sums, accelerated by iterated averaging of
  // consecutive partial sums (an Euler-type transform on the tail).
  function eta(t, sigma = 0.5) {
    const N = Math.max(120, Math.ceil(1.6 * Math.abs(t)) + 80), m = 60;
    const { xs, ys } = chain(t, N, sigma, true);
    let ax = Array.from(xs.slice(N - m)), ay = Array.from(ys.slice(N - m));
    for (let j = 0; j < m; j++) {
      for (let k = 0; k < ax.length - 1; k++) { ax[k] = (ax[k] + ax[k + 1]) / 2; ay[k] = (ay[k] + ay[k + 1]) / 2; }
      ax.pop(); ay.pop();
    }
    return [ax[0], ay[0]];
  }

  // complex log Gamma by recurrence shift + Stirling series
  function lgamma(re, im) {
    let sx = 0, sy = 0; // accumulates sum log(z+k), k < shift
    let x = re, y = im;
    while (x < 12) {
      sx += 0.5 * Math.log(x * x + y * y); sy += Math.atan2(y, x); x += 1;
    }
    // Stirling: (z-1/2)log z - z + log(2pi)/2 + 1/(12z) - 1/(360z^3) + 1/(1260z^5) - 1/(1680z^7)
    const lr = 0.5 * Math.log(x * x + y * y), li = Math.atan2(y, x);
    let rx = (x - 0.5) * lr - y * li - x + 0.5 * Math.log(2 * Math.PI);
    let ry = (x - 0.5) * li + y * lr - y;
    const d = x * x + y * y, ix = x / d, iy = -y / d; // 1/z
    const i2x = ix * ix - iy * iy, i2y = 2 * ix * iy;
    const coef = [1 / 12, -1 / 360, 1 / 1260, -1 / 1680];
    let px = ix, py = iy;
    for (const c of coef) { rx += c * px; ry += c * py; const nx = px * i2x - py * i2y; py = px * i2y + py * i2x; px = nx; }
    return [rx - sx, ry - sy];
  }

  // Riemann-Siegel theta
  function theta(t) { return lgamma(0.25, t / 2)[1] - (t / 2) * LN_PI; }

  // zeta(1/2 + it) = eta / (1 - 2^{1/2 - it})
  function zetaHalf(t) {
    const [ex, ey] = eta(t, 0.5);
    const r = Math.SQRT2, ph = -t * Math.LN2;
    const dx = 1 - r * Math.cos(ph), dy = -r * Math.sin(ph);
    const d = dx * dx + dy * dy;
    return [(ex * dx + ey * dy) / d, (ey * dx - ex * dy) / d];
  }

  // Hardy Z(t) = e^{i theta(t)} zeta(1/2+it): real in exact arithmetic; im part returned as a check
  function hardyZ(t) {
    const [zx, zy] = zetaHalf(t), th = theta(t);
    const c = Math.cos(th), s = Math.sin(th);
    return [zx * c - zy * s, zx * s + zy * c];
  }

  // zeros of Z on (0, tmax]: sign changes on a grid of step h, refined by bisection
  function zeros(tmax, h = 0.02) {
    const out = [];
    let a = 0.5, fa = hardyZ(a)[0];
    for (let b = a + h; b <= tmax + 1e-12; b += h) {
      const fb = hardyZ(b)[0];
      if (fa === 0 || fa * fb < 0) {
        let lo = a, hi = b, flo = fa;
        for (let i = 0; i < 50; i++) {
          const mid = (lo + hi) / 2, fm = hardyZ(mid)[0];
          if (flo * fm <= 0) hi = mid; else { lo = mid; flo = fm; }
        }
        out.push((lo + hi) / 2);
      }
      a = b; fa = fb;
    }
    return out;
  }

  function factor(n) { const f = []; for (let p = 2; p * p <= n; p++) { let e = 0; while (n % p === 0) { n /= p; e++; } if (e) f.push([p, e]); } if (n > 1) f.push([n, 1]); return f; }

  // ---------- v0.2 (2026-11-24): actual zeta off and on the line ----------
  const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
  const cdiv = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
  const cexp = (a) => { const r = Math.exp(a[0]); return [r * Math.cos(a[1]), r * Math.sin(a[1])]; };
  // n^w for real n > 0 and complex w
  const npow = (n, w) => cexp([w[0] * Math.log(n), w[1] * Math.log(n)]);

  // Euler-Maclaurin tail of sum n^{-s} from n = N on:
  //   N^{1-s}/(s-1) + N^{-s}/2 + sum_k B_2k/(2k)! s(s+1)...(s+2k-2) N^{-s-2k+1}
  const B2K = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510];
  function emTail(sigma, t, N) {
    const s = [sigma, t];
    let r = cdiv(npow(N, [1 - sigma, -t]), [sigma - 1, t]);
    const h = npow(N, [-sigma, -t]); r = [r[0] + h[0] / 2, r[1] + h[1] / 2];
    let poch = s, fact = 2, Npow = npow(N, [-sigma - 1, -t]);   // s, (2k)!, N^{-s-2k+1}
    const iN2 = 1 / (N * N);
    for (let k = 1; k <= B2K.length; k++) {
      const c = B2K[k - 1] / fact, term = cmul(poch, Npow);
      r = [r[0] + c * term[0], r[1] + c * term[1]];
      poch = cmul(cmul(poch, [sigma + 2 * k - 1, t]), [sigma + 2 * k, t]);
      fact *= (2 * k + 1) * (2 * k + 2); Npow = [Npow[0] * iN2, Npow[1] * iN2];
    }
    return r;
  }
  // terms the Euler-Maclaurin cut needs at height t (error ~ (|s|/(2 pi N))^16)
  const emN = (t) => Math.ceil(Math.abs(t)) + 20;
  // zeta(sigma + it) by Euler-Maclaurin: partial sum to N-1 plus the tail
  function zeta(sigma, t, N = emN(t)) {
    let x = 0, y = 0;
    for (let n = 1; n < N; n++) { const [a, b] = term(n, sigma, t); x += a; y += b; }
    const r = emTail(sigma, t, N); return [x + r[0], y + r[1]];
  }
  // log sin(x + iy), stable for large |y|
  function logSin(x, y) {
    if (y < 0) { const [a, b] = logSin(x, -y); return [a, -b]; }
    const e = Math.exp(-2 * y), qr = (e + 1) * Math.sin(x) / 2, qi = -(e - 1) * Math.cos(x) / 2;
    return [y + 0.5 * Math.log(qr * qr + qi * qi), Math.atan2(qi, qr)];
  }
  // chi(s) = 2^s pi^{s-1} sin(pi s / 2) Gamma(1 - s), so that zeta(s) = chi(s) zeta(1 - s)
  function chi(sigma, t) {
    const ls = logSin(Math.PI * sigma / 2, Math.PI * t / 2), lg = lgamma(1 - sigma, -t);
    return cexp([sigma * Math.LN2 + (sigma - 1) * LN_PI + ls[0] + lg[0], t * Math.LN2 + t * LN_PI + ls[1] + lg[1]]);
  }
  // Riemann-Siegel twins: zeta(s) = A + B + R with M = floor(sqrt(t / 2 pi)),
  //   A = sum_{n <= M} n^{-s},  B = chi(s) sum_{n <= M} n^{s-1}  (the 1 - sigma series, turned by chi),  R the remainder.
  // Returns the chain of A from 0, the chain of -B from 0, R and zeta.  The gap (A + R) - (-B) is zeta exactly.
  function rsTwins(sigma, t) {
    const M = Math.floor(Math.sqrt(Math.abs(t) / (2 * Math.PI))), c = chi(sigma, t);
    const ax = [0], ay = [0], bx = [0], by = [0];
    for (let n = 1; n <= M; n++) {
      const a = term(n, sigma, t), b = cmul(c, npow(n, [sigma - 1, t]));
      ax.push(ax[n - 1] + a[0]); ay.push(ay[n - 1] + a[1]); bx.push(bx[n - 1] - b[0]); by.push(by[n - 1] - b[1]);
    }
    const z = zeta(sigma, t), R = [z[0] - ax[M] + bx[M], z[1] - ay[M] + by[M]];
    return { M, chi: c, A: { xs: ax, ys: ay }, mB: { xs: bx, ys: by }, R, zeta: z };
  }
  // Euler-Maclaurin spiral: partial sums S_1..S_{N-1} of n^{-s}, then one closing arrow (the tail) that lands on zeta(s)
  function emSpiral(sigma, t, N) {
    N = Math.max(N, emN(t));
    const xs = new Float64Array(N + 1), ys = new Float64Array(N + 1);
    let x = 0, y = 0;
    for (let n = 1; n < N; n++) { const [a, b] = term(n, sigma, t); x += a; y += b; xs[n] = x; ys[n] = y; }
    const r = emTail(sigma, t, N); xs[N] = x + r[0]; ys[N] = y + r[1];
    return { xs, ys, N, tail: r };
  }

  const api = { term, chain, eta, lgamma, theta, zetaHalf, hardyZ, zeros, factor, emTail, emN, zeta, logSin, chi, rsTwins, emSpiral };
  if (typeof module !== "undefined") module.exports = api; else root.ZetaCore = api;
})(this);
