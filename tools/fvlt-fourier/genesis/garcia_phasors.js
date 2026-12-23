/* Shared phasor readout for the two original García plots. */
function createGarciaPhasors(state, scatter, redraw, presets) {
  const byId = id => document.getElementById(id);
  const frequency = byId('phasorY');
  const canvas = byId('phasorCanvas');
  const shiftButton = byId('phasorShift');
  const specialButton = byId('phasor390');
  const pageSize = 12;
  let selected = 1, endpoint = null, rows = [], page = 0, shift = 0;
  let scatterTransform = null, pointer = null;
  const signed = k => k > state.n / 2 ? k - state.n : k;
  const signLabel = k => k > 0 ? '+' + k : String(k).replace('-', '−');
  const fmt = x => (Math.abs(x) < 0.5e-8 ? 0 : x).toFixed(8);
  const color = k => signed(k) < 0 ? '#e9ae77' : '#7ed8f8';

  function renderPage() {
    const shown = rows.slice(page * pageSize, (page + 1) * pageSize);
    byId('phasorTeeth').textContent = shown.map(([k, count]) =>
      `k = ${signLabel(signed(k))} × ${count}`).join(' · ');
    byId('phasorPager').hidden = rows.length <= pageSize;
    byId('phasorPage').textContent = `${page + 1} / ${Math.ceil(rows.length / pageSize)}`;
    byId('phasorPrev').disabled = page === 0;
    byId('phasorNext').disabled = (page + 1) * pageSize >= rows.length;
  }

  function drawWheel() {
    const bounds = canvas.getBoundingClientRect();
    const dpr = Math.min(window.devicePixelRatio || 1, 3);
    canvas.width = Math.max(1, Math.round(bounds.width * dpr));
    canvas.height = Math.max(1, Math.round(bounds.height * dpr));
    if (!rows.length) return;
    const ctx = canvas.getContext('2d');
    ctx.scale(dpr, dpr);
    const ox = bounds.width / 2, oy = bounds.height / 2;
    const radius = Math.min(ox - 18, oy - 15);
    if (radius < 1) return;
    function line(ax, ay, bx, by) {
      ctx.beginPath(); ctx.moveTo(ax, ay); ctx.lineTo(bx, by); ctx.stroke();
    }
    ctx.strokeStyle = '#31404a';
    line(ox-radius-10, oy, ox+radius+10, oy);
    line(ox, oy-radius-7, ox, oy+radius+7);
    ctx.beginPath(); ctx.arc(ox, oy, radius, 0, Math.PI*2); ctx.stroke();
    const stride = Math.max(1, Math.ceil(rows.length / 512));
    for (let i = 0; i < rows.length; i += stride) {
      const [k] = rows[i];
      const angle = 2*Math.PI*k/state.n;
      const c = Math.cos(angle), s = -Math.sin(angle);
      const px = ox+radius*c, py = oy+radius*s;
      ctx.strokeStyle = ctx.fillStyle = color(k);
      ctx.lineWidth = rows.length < 20 ? 1.7 : 0.65;
      line(ox, oy, px, py);
      ctx.beginPath();
      ctx.moveTo(px,py);
      ctx.lineTo(px-8*c+3*s, py-8*s-3*c);
      ctx.lineTo(px-8*c-3*s, py-8*s+3*c);
      ctx.closePath(); ctx.fill();
      if (rows.length <= 3) {
        ctx.font = '11px monospace'; ctx.textAlign = c >= 0 ? 'right' : 'left';
        ctx.fillText(signLabel(signed(k)), px-c*5, py+(s>0.001 ? 14 : -7));
      }
    }
    ctx.fillStyle = '#faf3c6';
    ctx.beginPath(); ctx.arc(ox, oy, 2.4, 0, Math.PI*2); ctx.fill();
  }

  function select(y, note) {
    if (!state.bounds || !Number.isSafeInteger(y)) return;
    selected = ((y % state.n) + state.n) % state.n;
    frequency.value = selected;
    const counts = new Map();
    for (const x of state.X) {
      const k = (x * selected) % state.n;
      counts.set(k, (counts.get(k) || 0) + 1);
    }
    rows = [...counts].sort((a,b) => signed(a[0]) - signed(b[0]));
    let re=0, im=0;
    for (const [k, copies] of rows) {
      const angle = 2*Math.PI*signed(k)/state.n;
      re += copies*Math.cos(angle); im += copies*Math.sin(angle);
    }
    endpoint = [re, im];
    byId('phasorReadout').textContent =
      `σ(${selected}) ≈ ${fmt(re)} ${im < -0.5e-8 ? '−' : '+'} ${fmt(Math.abs(im))}i`;
    byId('phasorDetails').textContent = `${state.X.length} phasors · ${rows.length} distinct ${rows.length === 1 ? 'tooth' : 'teeth'}. k = xy mod ${state.n}, shown signed; × gives copies.`
      + (rows.length > 512 ? ' The wheel samples at most 512 directions. The list includes every tooth.' : '');
    const special = !specialButton.hidden && selected === 390;
    const sampled = selected % state.pointStride === 0 && selected / state.pointStride < state.nPoints;
    byId('phasorHint').textContent = special ? 'Six conjugate pairs give 12 cos(2π/77).'
      : note || (sampled ? 'Tap a dot or enter its frequency.' : 'This frequency lies between plotted samples. Its ring marks the computed endpoint.');
    page = 0;
    drawWheel(); renderPage();
  }

  function clear() {
    endpoint = null; rows = []; scatterTransform = null; page = 0;
    frequency.disabled = true;
    shiftButton.hidden = specialButton.hidden = byId('phasorPager').hidden = true;
    for (const id of ['phasorReadout','phasorDetails','phasorTeeth','phasorHint']) byId(id).textContent = '';
    drawWheel();
  }

  function ready() {
    frequency.disabled = false;
    const figure = presets.find(([,n,a,r]) => n === state.n && a === state.a && r === state.r);
    const id = figure && figure[0];
    shift = id === '1a' ? 3 : id === '8f' ? 6 : 0;
    shiftButton.hidden = !shift;
    if (shift) shiftButton.textContent = `+ n/${shift} · rotate ${360/shift}°`;
    specialButton.hidden = id !== '8f';
    select(1);
  }

  function highlight(proj, ctx) {
    scatterTransform = proj;
    if (!endpoint) return;
    const [x,y] = proj(...endpoint);
    ctx.save(); ctx.beginPath(); ctx.arc(x,y,6.5,0,Math.PI*2);
    ctx.strokeStyle = '#07090b'; ctx.lineWidth = 3.5; ctx.stroke();
    ctx.strokeStyle = '#fff1a8'; ctx.lineWidth = 1.5; ctx.stroke(); ctx.restore();
  }

  function pick(clientX, clientY) {
    if (!scatterTransform || !state.points || !state.nPoints) return;
    const box = scatter.getBoundingClientRect();
    const sx = clientX-box.left, sy = clientY-box.top;
    let index=-1, nearest=12*12;
    for (let i=0; i<state.nPoints; i++) {
      const [x,y] = scatterTransform(state.points[i*3], state.points[i*3+1]);
      const dist=(x-sx)**2 + (y-sy)**2;
      if (dist < nearest) { nearest=dist; index=i; }
    }
    if (index < 0) return;
    const y = index * state.pointStride;
    select(y, 'Selected a plotted frequency. A dot can represent several frequencies.');
    redraw();
  }

  scatter.addEventListener('pointerdown', e => {
    if (!e.isPrimary || e.button !== 0) { pointer = null; return; }
    pointer = {id:e.pointerId,x:e.clientX,y:e.clientY};
  });
  scatter.addEventListener('pointermove', e => {
    if (pointer && Math.hypot(e.clientX-pointer.x, e.clientY-pointer.y) > 5) pointer = null;
  });
  scatter.addEventListener('pointercancel', () => { pointer = null; });
  scatter.addEventListener('pointerup', e => {
    if (pointer && pointer.id === e.pointerId && Math.hypot(e.clientX-pointer.x,e.clientY-pointer.y) <= 5) {
      pick(e.clientX,e.clientY);
    }
    pointer = null;
  });
  frequency.addEventListener('change', () => {
    const y = frequency.valueAsNumber;
    if (!Number.isSafeInteger(y)) { frequency.value = selected; return; }
    select(y); redraw();
  });
  shiftButton.addEventListener('click', () => {
    if (!shift) return;
    select(selected + state.n/shift, `Every tooth turns by ${360/shift}°. The endpoint turns by the same angle.`);
    redraw();
  });
  specialButton.addEventListener('click', () => { select(390); redraw(); });
  byId('phasorPrev').addEventListener('click', () => { if (page > 0) { page--; renderPage(); } });
  byId('phasorNext').addEventListener('click', () => {
    if ((page+1)*pageSize < rows.length) { page++; renderPage(); }
  });
  window.addEventListener('resize', drawWheel);
  return {clear, ready, highlight};
}
