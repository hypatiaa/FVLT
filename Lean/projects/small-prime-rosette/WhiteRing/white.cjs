'use strict';
// node white.cjs [path/to/guide.html] in Node 24. No third-party packages.
const fs=require('fs'),path=require('path'),assert=require('assert'),crypto=require('crypto');
const text=fs.readFileSync(process.argv[2]||path.join(__dirname,'guide.html'),'utf8').replaceAll('\r\n','\n');
assert.equal(crypto.createHash('sha256').update(text).digest('hex'),'b044f6357a3d3de02991aa575c59ef06ae6437d72aef48b44e205f333c57c9fb');
const lines=text.split('\n');
const setup=Function('document',lines.slice(615,758).join('\n').split('  function sync()')[0]+'\nrebuild();return {Q,modes,gears,zoom,C:M[X],phasors,averages,read(tick){t=tick;render();return [+ring.cx/zoom,-ring.cy/zoom]}}');
const element=()=>({style:{},setAttribute(k,v){this[k]=v},replaceChildren(){},append(){},prepend(){}});
const all=[],raw=[];
for(const X of [9,12,18,25,30]){
 const dom={rosCut:{value:X},rosView:{value:'picker'}};
 const {Q,modes,gears,zoom,C,phasors,averages,read}=setup({getElementById(id){return dom[id]??=element()},createElementNS:element,createElement:element});
 assert.equal(new Set(modes.map(b=>b.e%Q)).size,modes.length);
 const moving=modes.filter(b=>b.e&&b.c),E=moving.reduce((s,b)=>s+b.c*b.c,0);
 let x=0,y=0,seq=[],prefix=[[0,0]];
 for(let m=1;m<=Q;m++){
  const [u,v]=phasors(m),a=u/zoom-C,b=-v/zoom;
  seq.push([a,b]); x+=a;y+=b;prefix.push([x,y]);
  const [ax,ay]=averages[m-1];
  assert(Math.hypot(ax/zoom-C-x/m,-ay/zoom-y/m)<1e-10);
 }
 assert(Math.hypot(x,y)<1e-8);
 for(const m of [1,10,Q/2,Q]){
  const [u,v]=read(m===Q?m:m+.7);
  assert(Math.hypot(u-C-prefix[m][0]/m,v-prefix[m][1]/m)<1e-10);
  if(X===12) console.log('white',m,u,v);
 }
 const eig=moving.reduce((s,b)=>s+b.c**2/(2*Math.sin(Math.PI*b.e/Q)**2),0);
 const mx=prefix.slice(1).reduce((s,[u,v])=>Math.max(s,Math.hypot(u,v)),0);
 let sx=0,sy=0,s2=0;
 for(const [u,v] of prefix.slice(0,Q)){sx+=u;sy+=v;s2+=u*u+v*v}
 assert(Math.abs(2*(s2/Q-(sx/Q)**2-(sy/Q)**2)-eig)<1e-7);
 let half;
 for(let m=1;m<=Q;m++){
  let spectral=0;
  for(const {e,c} of moving)spectral+=(c*Math.sin(Math.PI*(m*e%Q)/Q)/Math.sin(Math.PI*e/Q))**2;
  const shuffle=E*m*(Q-m)/(Q-1);
  if(m===Q/2)half=[spectral,shuffle];
  if(X===12||m===Q/2){
   let direct=0;
   for(let j=0;j<Q;j++){
    const [a,b]=prefix[j],[u,v]=prefix[(j+m)%Q];direct+=((u-a)**2+(v-b)**2)/Q;
   }
   assert(Math.abs(direct-spectral)<1e-7);
  }
  const [u,v]=prefix[m];
  raw.push([X,m,C+u/m,v/m,spectral,shuffle]);
 }
 console.log({X,Q,E,eig,shuffled:(Q+1)*E/6,half,mx});
 all.push({X,Q,C,moving,E,meanSquared:eig,shuffleMeanSquared:(Q+1)*E/6,half,maxMagnitudeAtViewerStart:mx});
 if(X===12)plot(seq,C,raw.filter(r=>r[0]===12));
}
fs.writeFileSync(path.join(__dirname,'summary.json'),JSON.stringify(all,null,2)+'\n');
fs.writeFileSync(path.join(__dirname,'ticks.csv'),'X,tick,ringRe,ringIm,meanSquareCenteredSumCyclicStarts,meanSquareCenteredSumRandomOrder\n'+raw.map(r=>r.join(',')).join('\n')+'\n');
function plot(seq,C,rows) {
 let seed=12;
 const order=[...seq];
 for(let i=order.length-1;i>0;i--){
  seed=(Math.imul(1664525,seed)+1013904223)>>>0;
  const j=Math.floor((i+1)*seed/4294967296);
  [order[i],order[j]]=[order[j],order[i]];
 }
 const mint='#7be3ba',gold='#ffc776',white='#f0f7f5',dim='#a2b6b1',grid='#39534a';
 let svg='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 820 650" width="820" height="650" style="font-family:system-ui,sans-serif"><rect width="820" height="650" rx="18" fill="#0e1a16"/>';
 const label=(x,y,s,size=15,c=white,a='start')=>svg+='<text x="'+x+'" y="'+y+'" fill="'+c+'" text-anchor="'+a+'" font-size="'+size+'">'+s+'</text>';
 const line=(points,col=grid,w=1)=>svg+='<polyline fill="none" points="'+points.map(p=>p.map(v=>v.toFixed(2)).join(',')).join(' ')+'" stroke="'+col+'" stroke-width="'+w+'" stroke-linejoin="round"/>';
 const dot=([x,y],r,c,f=c)=>svg+='<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+f+'" stroke="'+c+'" stroke-width="1.5"/>';
 label(28,39,'Same 72 points. Same center. Different paths.',24);
 label(28,67,'Cutoff 12   /   White rings mark running means. Both finish at the gold center.',16,dim);
 const means=arr=>{let x=0,y=0;return arr.map(([a,b],i)=>[(x+=a)/(i+1),(y+=b)/(i+1)])};
 const pair=[means(seq),means(order)];
 const scale=Math.min(165/Math.max(...pair.flat().map(([x])=>Math.abs(x))),109/Math.max(...pair.flat().map(([,y])=>Math.abs(y))));
 for(let i=0;i<2;i++){
  const cx=210+400*i,cy=237, pts=pair[i].map(([x,y])=>[cx+x*scale,cy-y*scale]);
  label(cx,104,i?'One shuffle':'Wheel order',18,i?gold:mint,'middle');
  line([[cx-180,cy],[cx+180,cy]]);line([[cx,cy-116],[cx,cy+116]]);
  line(pts,i?gold:mint,1.8);
  for(const j of [0,1,2,3,4,9,35,71]) dot(pts[j],j===71?8:4,white,'none');
  dot([cx,cy],3,gold);
 }
 label(28,392,'How far does the centered sum wander?',21);
 label(28,419,'Mean squared distance before dividing by the tick count',15,dim);
 const pos=(j,v)=>[58+j*10,583-1.14*v];
 for(let v=0;v<=100;v+=50){line([pos(0,v),pos(72,v)]);label(47,588-v*1.14,v,14,dim,'end')}
 for(let m=0;m<=72;m+=12) label(pos(m,0)[0],605,m,14,dim,'middle');
 for(let col of [4,5])line([pos(0,0),...rows.map(r=>pos(r[1],r[col]))],col===4?mint:gold,2.7);
 label(34,636,'All cyclic starts',16,mint); label(318,636,'All shuffles',16,gold);label(776,636,'Tick count',14,dim,'end');
 fs.writeFileSync(path.join(__dirname,'comparison.svg'),svg+'</svg>');
}


