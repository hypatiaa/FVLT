import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import vm from 'node:vm';
import assert from 'node:assert/strict';

const html = readFileSync(new URL('./index.html', import.meta.url), 'utf8');
const required = [
  'Combined Formula Instrument',
  'N=40 · q=8 · χ₄',
  'N=84 · q=21 · pair (1,7)',
  'oddPairCross',
  'cross21_vanishes',
  'uniform aggregate FAR-25 cancellation bound',
  'body.dataset.tests'
];
const missing = required.filter(x => !html.includes(x));
if (missing.length) {
  console.error('FAIL missing:', missing.join(', '));
  process.exit(1);
}
if (/https?:\/\//.test(html)) {
  console.error('FAIL viewer must remain offline/self-contained');
  process.exit(1);
}
const script = html.match(/<script>([\s\S]*)<\/script>/)?.[1];
if (!script) throw new Error('embedded script not found');
const instrument = new vm.Script(script, { filename: 'index.html#instrument' });
console.log('PASS embedded JavaScript parses');

const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return Math.abs(a); };
const factors = n => { const out=[]; for(let p=2;p*p<=n;p++) if(n%p===0){let e=0;while(n%p===0){n/=p;e++;}out.push([p,e]);}if(n>1)out.push([n,1]);return out; };
const mu = n => { const f=factors(n); return f.some(x=>x[1]>1)?0:(f.length%2?-1:1); };
const fixture = (N, q, char) => {
  const U=Array.from({length:q},(_,i)=>i).filter(a=>gcd(a,q)===1);
  const ds=Array.from({length:q},(_,i)=>i+1).filter(g=>q%g===0);
  const M=[0]; let s=0; for(let n=1;n<=N;n++){s+=mu(n);M[n]=s;}
  const sec=Object.fromEntries(ds.map(g=>[g,0]));
  for(let k=1;k<=N;k++){
    const g=gcd(k,q);
    sec[g]+=M[Math.floor(N/k)]*(-U.reduce((x,a)=>x+((k*a)%q)/q*char(a),0)/U.length);
  }
  const total=Object.values(sec).reduce((x,y)=>x+y,0);
  const separate=Object.values(sec).reduce((x,y)=>x+y*y,0);
  return {sec,total,combined:total*total,separate,cross:total*total-separate};
};
const q8=fixture(40,8,a=>a%4===1?1:-1);
if(Math.abs(q8.sec[1]-.25)>1e-12||Math.abs(q8.sec[2]+1)>1e-12||Math.abs(q8.cross+.5)>1e-12) throw new Error('q8 fixture failed');
console.log('PASS q8 exact-value regression: 1/4, -1, cross -1/2');
const sums=[1,2].map(b=>Array.from({length:21},(_,i)=>i).filter(a=>gcd(a,21)===1&&a%3===b).reduce((x,a)=>x+a,0));
if(sums[0]!==63||sums[1]!==63) throw new Error('q21 fibre fixture failed');
console.log('PASS q21 fibre regression: 63 = 63');
if(!html.includes('@media(max-width:650px)')||!html.includes('.card,.card.wide{grid-column:1/-1')) throw new Error('mobile layout contract missing');
console.log('PASS responsive contract: single-column mobile breakpoint');

// Execute the actual offline script and event handlers. Canvas drawing is
// stubbed here, so these assertions cover state and text, not browser layout.
const canvasContext = new Proxy({}, { get: (target, key) => target[key] ?? (() => {}) });
const controls = new Map();
function element() {
  const handlers = new Map();
  return {
    dataset: {}, value: '', width: 520, height: 330,
    addEventListener: (name, listener) => handlers.set(name, listener),
    fire(name, value) {
      if (value !== undefined) this.value = value;
      handlers.get(name)({ target: this });
    },
    setAttribute(name, value) { this[name] = value; },
    getContext: () => canvasContext,
    getBoundingClientRect: () => ({left:0,top:0,width:520,height:330}),
    setPointerCapture() {},
    emit(name, fields) {
      handlers.get(name)({target:this,preventDefault(){},shiftKey:false,...fields});
    },
  };
}
function select(selector) {
  if (!controls.has(selector)) controls.set(selector, element());
  return controls.get(selector);
}
const buttons = ['all', 'odd', 'selected'].map(proj => {
  const button = element();
  button.dataset.proj = proj;
  return button;
});
const body = element();
let scheduledFrame;
const context = vm.createContext({
  requestAnimationFrame(callback) { scheduledFrame = callback; return 1; },
  cancelAnimationFrame() { scheduledFrame = null; },
  document: {
  querySelector: select, querySelectorAll: () => buttons, body,
}});
instrument.runInContext(context);
const value = id => select('#'+id).textContent;
assert.equal(body.dataset.tests, 'pass');
assert.deepEqual(['combined','separate','cross'].map(value), ['9/16','17/16','−1/2']);
assert.match(select('#ledger').innerHTML, /−5\/4/);
assert.match(value('deflation'), /sector A_g=BᵣH=0\.25/);
buttons[2].fire('click');
assert.match(value('projectionReadout'), /kept energy 0\.5625 \/ 0\.8125 · discarded 0\.25/);
select('#anchor').fire('change', '3');
assert.match(select('#ledger').innerHTML, /class="hot"><td>3\/8/);
select('#k').fire('input', '4');
assert.match(value('deflation'), /does not divide r=2/);
select('#fixture').fire('change', 'q8positive');
assert.deepEqual(['combined','separate','cross'].map(value), ['9/16','5/16','1/4']);
select('#fixture').fire('change', 'q21');
assert.equal(body.dataset.tests, 'pass');
assert.match(select('#fibers').innerHTML, /1 \+ 4 \+ 10 \+ 13 \+ 16 \+ 19 = 63/);
assert.match(value('fiberResult'), /at N=84: 0/);
assert.match(select('#penReadout').innerHTML, /lift \(21, 5\), quotient winding 16/);
assert.match(select('#penReadout').innerHTML, /c=0: lift \(21, 0\), quotient winding 21/);
assert.match(select('#penReadout').innerHTML, /lift \(21, -5\), quotient winding 26/);
select('#penBranches').fire('change','0');
assert.match(select('#penReadout').innerHTML, /c=0:/);
assert.doesNotMatch(select('#penReadout').innerHTML, /c=[-]?1:/);
vm.runInContext(`
  const zero = penGeometry.data.points(0,.137)[0];
  if (zero[0] !== zero[1]) throw Error('zero branch diagonal');
`,context);
select('#penBranches').fire('change','both');
assert.doesNotMatch(select('#penReadout').innerHTML, /c=0:/);
select('#penBranches').fire('change','odd');
const speed=select('input[name="penSpeed"]:checked');
const rates=[...html.matchAll(/name="penSpeed" value="([^"]+)"( checked)?/g)];
assert.deepEqual(rates.map(m=>Number(m[1])),[.125,.25,.5,1,2]);
speed.value=rates.find(m=>m[2])[1];
assert.equal(speed.value,'0.5');
select('#penPlay').fire('click');
scheduledFrame(100);
scheduledFrame(200);
const clock=select('#penClock');
assert.ok(Math.abs(clock.value-50/8500)<1e-10);
let time=200;
for(const rate of rates){
  const before=Number(clock.value);
  speed.value=rate[1];
  scheduledFrame(time+=100);
  assert.ok(Math.abs(clock.value-before-100*Number(rate[1])/8500)<1e-10);
}
select('#penPlay').fire('click');
assert.equal(scheduledFrame, null);
select('#penRow').fire('click');
assert.match(select('#penReadout').innerHTML, /s = 1 of 42/);
select('#flatMode').fire('change','quotient');
assert.match(value('flatCaption'), /Affine Hopf quotient/);
select('#flatMode').fire('change','shadow');
assert.match(value('flatCaption'), /XZ projection/);
select('#penBranches').fire('change','1');
assert.doesNotMatch(select('#penReadout').innerHTML,/c=-1:/);
select('#penReset').fire('click');
assert.match(select('#penReadout').innerHTML, /s = 0 of 42/);
vm.runInContext(`
  const v = liftedViews(0,0,1);
  if (Math.abs(v.hopf[0]-1)>1e-12 || Math.abs(v.hopf[2])>1e-12) throw Error('balanced Hopf fixture');
  const w = liftedViews(.9,.3,2), shifted = liftedViews(1.9,1.3,2);
  if (Math.hypot(...w.hopf.map((x,i)=>x-shifted.hopf[i]))>1e-12) throw Error('common Hopf phase');
  if (Math.abs(Math.hypot(...w.hopf)-1)>1e-12) throw Error('sphere radius');
`,context);
console.log('PASS pens: shared clock, animation, branch selection, both flat projection switches, row placement, Hopf norm and common-phase invariance');
const torus=select('#penTorus'),flat=select('#penFlat'),hopf=select('#penHopf');
const camera=index=>JSON.parse(vm.runInContext(`JSON.stringify(cameras[${index}])`,context));
const initial=camera(1),phase=value('penReadout');
torus.emit('pointerdown',{button:2,pointerType:'mouse',pointerId:1,clientX:160,clientY:120});
torus.emit('pointermove',{buttons:2,pointerType:'mouse',pointerId:1,clientX:200,clientY:140});
assert.equal(camera(1).x,40);
assert.equal(camera(1).y,20);
torus.emit('pointerdown',{button:0,pointerId:2,clientX:300,clientY:140});
torus.emit('pointermove',{pointerId:2,clientX:350,clientY:140});
assert.equal(camera(1).zoom,1.5);
torus.emit('pointercancel',{pointerId:2});
torus.emit('pointerup',{pointerId:1});
torus.emit('keydown',{key:'ArrowUp',shiftKey:true});
assert.notEqual(camera(1).pitch,initial.pitch);
assert.equal(camera(2).zoom,1);
hopf.emit('wheel',{clientX:200,clientY:150,deltaY:-50,deltaMode:0});
assert.ok(camera(2).zoom>1);
const afterWheel=camera(2);
assert.ok(Math.abs((200-260-afterWheel.x)/afterWheel.zoom-(200-260))<1e-12);
flat.emit('keydown',{key:'ArrowRight',shiftKey:true});
assert.notEqual(camera(0).yaw,0);
torus.emit('keydown',{key:'Home'});
assert.deepEqual(camera(1),initial);
assert.equal(value('penReadout'),phase);
console.log('PASS cameras: drag pan, pinch center and zoom, pitch, wheel anchor, flat rotation, independent view state, reset, and stable pen phase');
select('#penBranches').fire('change','odd');
const head=branch=>vm.runInContext(`JSON.stringify(penGeometry.data.points(${branch},.3))`,context);
const zeroBefore=head(0),outerBefore=head(1),windingsBefore=select('#penReadout').innerHTML;
select('#carrierBeta').fire('input','60');
assert.match(value('carrierReadout'), /β\/π = 1\/2.*β\/π = 3\/2/);
assert.notEqual(head(0),zeroBefore);
assert.equal(head(1),outerBefore);
assert.equal(select('#penReadout').innerHTML,windingsBefore);
select('#penBranches').fire('change','both');
assert.equal(select('#carrierBeta').disabled,true);
console.log('PASS transverse carrier: beta shifts the zero head across longitudes, preserves winding and keeps the arithmetic mirror pair fixed');
select('#order').fire('change', '0');
assert.equal(select('#k').disabled, true);
assert.match(value('fiberResult'), /at N=0: 0/);
select('#order').fire('change', '1');
assert.match(value('fiberResult'), /at N=1: 0/);
select('#order').fire('change', '512');
assert.match(value('fiberResult'), /at N=512: 0/);
select('#additiveConductor').fire('change', '3');
assert.match(value('additiveReadout'), /energy 21 → 21\/2/);
select('#reset').fire('click');
assert.match(value('fiberResult'), /at N=84: 0/);
console.log('PASS viewer runtime: fixture switching, signed energy, conductor filtering, anchor/row tracing, zero and maximum cutoffs, additive averaging, and reset');
console.log('PASS static contract: 7/7 markers');
console.log('PASS offline: no remote URLs');
const api=vm.runInContext('({state,config,compute,selfChecks,renderEnergy,parity,fmt})',context);
assert.equal(api.fmt(-0.0000001),'0');
let energies=0,anchors=0;
for(const q of [8,21]){
  api.state.q=q;
  const {chars,units}=api.config();
  for(const ch of chars)for(let a=-2*q;a<=2*q;a++){
    const r=((a%q)+q)%q;
    const z=ch.value(a);
    assert.deepEqual(z,ch.value(r));
    assert.ok(Math.abs(Math.hypot(...z)-(units.includes(r)?1:0))<1e-12);
  }
  for(let N=0;N<=512;N++){
    api.state.N=N;
    const d=api.compute();
    api.selfChecks(d);
    assert.equal(body.dataset.tests,'pass',q+' at '+N);
    assert.equal((select('#selfChecks').innerHTML.match(/N\/A/g)||[]).length,q===8&&N!==40?2:1);
    anchors+=units.length;
    for(const [i,c] of d.coeffs.entries()){
      api.state.char=i;
      api.renderEnergy(c,d);
      const label=value('cross').replace(/^≈ /,'');
      assert.doesNotMatch(label,/^[-−]0$/);
      assert.equal(select('#cross').className,label==='0'?'neutral':/^[-−]/.test(label)?'neg':'pos');
      const raw=Number(select('#cross').dataset.raw);
      assert.ok(Number.isFinite(raw));
      assert.equal(label==='0',Math.abs(raw)<5e-7);
      energies++;
    }
  }
}
Object.assign(api.state,{q:21,N:84,char:6});
const damaged=api.compute();
damaged.numerators[1][1]++;
api.selfChecks(damaged);
assert.match(select('#selfChecks').innerHTML,/FAIL<br><b>Farey counts/);
const altered=api.compute();
const c=altered.coeffs.find(c=>api.parity(c.ch,21)==='odd');
c.by[1]=[1,0]; c.by[7]=[1,0];
api.selfChecks(altered);
assert.match(select('#selfChecks').innerHTML,/FAIL<br><b>q21 odd/);
console.log('PASS',anchors,'Farey anchors,',energies,'energy labels, character extension and two injected faults');
console.log('SHA-256', createHash('sha256').update(html).digest('hex'));
