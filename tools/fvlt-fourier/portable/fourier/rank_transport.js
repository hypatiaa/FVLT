/* Exact maximum matching for a union of rank-specific intervals on the center line. */
"use strict";
const SCALE=65536;
const sign=x=>x>0n?1:x<0n?-1:0;
function floorCenter(a) {
  let t=Math.floor(Math.sqrt(a)*SCALE);
  const a2=BigInt(a)*BigInt(SCALE)**2n;
  if(BigInt(t)**2n>a2) --t;
  else if(BigInt(t+1)**2n<=a2) ++t;
  return t;
}
function diff(a,b) {return a>=b?{a,b}:{a:b,b:a};}
// Compare sqrt(a)-sqrt(b) with sqrt(c)-sqrt(d) by squaring positive sides.
function compareEdges(x,y){
  const a=BigInt(x.a),b=BigInt(x.b),c=BigInt(y.a),d=BigInt(y.b),u=a+b-c-d;
  if(u<0n)return -compareEdges(y,x);
  const v=4n*(a*b-c*d)-u*u;
  return v<0n?1:sign(16n*u*u*c*d-v*v);
}
function tickRadius(tick){return {tick,scaled:tick};}
function edgeRadius(a,b){return {...diff(a,b),scaled:Math.abs(floorCenter(a)-floorCenter(b))};}
function scaledSqrtRadius(cutoff,numerator,denominator){
  const squaredNumerator=BigInt(cutoff)*BigInt(numerator)**2n;
  const squaredDenominator=BigInt(denominator)**2n;
  const ticksSquared=squaredNumerator*BigInt(SCALE)**2n;
  let scaled=Math.floor(Math.sqrt(cutoff)*numerator/denominator*SCALE);
  while(BigInt(scaled)**2n*squaredDenominator>ticksSquared)--scaled;
  while(BigInt(scaled+1)**2n*squaredDenominator<=ticksSquared)++scaled;
  return {squaredNumerator,squaredDenominator,scaled};
}
function within(a,b,delta,R,strict=false){
  const margin=delta-R.scaled;
  if(margin>2)return false;
  if(margin< -2)return true;
  let cmp;
  if(R.squaredNumerator!==undefined){
    const x=BigInt(Math.min(a,b))*R.squaredDenominator;
    const excess=BigInt(Math.max(a,b))*R.squaredDenominator-x-R.squaredNumerator;
    cmp=excess<0n?-1:sign(excess**2n-4n*x*R.squaredNumerator);
  }else if(R.tick===undefined)cmp=compareEdges(diff(a,b),R);
  else {
    // Scale the radicands so the test radius is an integer.
    const x=BigInt(Math.min(a,b))*BigInt(SCALE)**2n,y=BigInt(Math.max(a,b))*BigInt(SCALE)**2n,s=BigInt(R.tick)**2n;
    const e=y-x-s;cmp=e<0n?-1:sign(e*e-4n*x*s);
  }
  return strict?cmp<0:cmp<=0;
}
function layout(groups) {
  const runs=[],count=groups.reduce((n,g)=>n+(g?.length||0),0);
  const values=new Float64Array(count), coords=new Float64Array(count),ranks=new Uint8Array(count);
  let at=0;
  groups.forEach((g,rank)=>{
    runs[rank]=[at,at+g.length];values.set(g,at);ranks.fill(rank,at,at+g.length);
    for(const a of g)coords[at++]=floorCenter(a);
  });
  return {runs,count,values,coords,ranks};
}
function allowed(p,n,policy) {
  return p===n || (p===4&&(n===2||n===6)) || (policy>=1&&p===8&&n===6)
    || (policy>=2&&p===8&&n===10) || (policy===3&&p===10&&n===8);
}
function next(par,i){
  while(par[i]!==i){par[i]=par[par[i]];i=par[i];}
  return i;
}
function lower(list,v){let l=0,h=list.length;while(l<h){const m=(l+h)>>>1;if(list[m]<v)l=m+1;else h=m;}return l;}
function instrument(band,policy) {
  const P=layout(band.plus),N=layout(band.minus),routes=[];
  for(const [k,run] of P.runs.entries()) {
    if(!run)continue;routes[k]=[];
    N.runs.forEach(([start,end],n)=>{if(allowed(k,n,policy))routes[k].push({n,start,end,
      lo:new Int32Array(run[1]-run[0]),hi:new Int32Array(run[1]-run[0])});});
  }
  function intervals(R,strict) {
    P.runs.forEach(([start,end],rank)=>{
      for(const e of routes[rank]){
        let lo=e.start,hi=lo;
        for(let i=start;i<end;i++){
          const a=P.values[i],x=P.coords[i];
          while(lo<e.end && N.values[lo]<a && !within(a,N.values[lo],x-N.coords[lo],R,strict))++lo;
          if(hi<lo)hi=lo;
          while(hi<e.end && (N.values[hi]<a || within(a,N.values[hi],N.coords[hi]-x,R,strict)))++hi;
          e.lo[i-start]=lo;e.hi[i-start]=hi;
        }
      }
    });
  }
  // Match all shortest augmenting paths without enumerating dense edges.
  // Each negative vertex is scanned once per BFS. DFS shares a successor
  // structure within each rank and BFS level for exhausted neighbors.
  let previous=null;
  function solve(R,strict=false,target=Infinity){
    intervals(R,strict);
    const pm=new Int32Array(P.count).fill(-1),nm=new Int32Array(N.count).fill(-1);
    let matched=0;
    if(previous) {
      for(let i=0;i<P.count;i++){
        const j=previous[i];if(j<0)continue;
        if(within(P.values[i],N.values[j],Math.abs(P.coords[i]-N.coords[j]),R,strict)){
          pm[i]=j;nm[j]=i;++matched;
        }
      }
    }
    const order=[];
    P.runs.forEach(([start,end],rank)=>routes[rank].forEach(e=>order.push({start,end,rank,e})));
    order.sort((x,y)=>Number(x.rank!==x.e.n)-Number(y.rank!==y.e.n));
    for(const {start,end,e} of order){
      let j=e.start;
      for(let i=start;i<end;i++){
        if(pm[i]>=0)continue;
        const k=i-start;j=Math.max(j,e.lo[k]);
        while(j<e.hi[k]&&nm[j]>=0)++j;
        if(j<e.hi[k]){pm[i]=j;nm[j++]=i;++matched;}
      }
    }
    const lp=new Int32Array(P.count),ln=new Int32Array(N.count),queue=new Int32Array(P.count),par=new Int32Array(N.count+1);
    for(;;){
      if(matched>=target){previous=pm;return {feasible:true};}
      lp.fill(-1);ln.fill(-1);for(let j=0;j<par.length;j++)par[j]=j;
      let size=0,shortest=Infinity;
      for(let i=0;i<pm.length;i++)if(pm[i]<0){queue[size++]=i;lp[i]=0;}
      for(let t=0;t<size;t++){
        const i=queue[t],level=lp[i];if(level>=shortest)break;
        const rank=P.ranks[i],k=i-P.runs[rank][0];
        for(const e of routes[rank]){
          for(let j=next(par,e.lo[k]);j<e.hi[k];j=par[j]){
            par[j]=next(par,j+1); ln[j]=level;
            const mate=nm[j];
            if(mate<0)shortest=level+1;
        else if(lp[mate]<0){queue[size++]=mate;lp[mate]=level+1;}
          }
        }
      }
      if(shortest===Infinity)break;
      const levels=[];
      for(let j=0;j<N.count;j++){
        const d=ln[j];if(d<0 || (d===shortest-1 ? nm[j]>=0 : nm[j]<0))continue;
        const rank=N.ranks[j];levels[rank]??=new Map();
        const m=levels[rank];if(!m.has(d))m.set(d,{list:[]});m.get(d).list.push(j);
      }
      for(const m of levels)if(m)for(const b of m.values())b.par=Int32Array.from({length:b.list.length+1},(_,i)=>i);
      let gained=0;
      const path=[],edges=[];
      for(let i0=0;i0<P.count;i0++){
        if(pm[i0]>=0)continue;path.length=0;edges.length=0;path.push(i0);
        while(path.length){
          const i=path[path.length-1],d=path.length-1,rank=P.ranks[i],k=i-P.runs[rank][0];
          let j=-1;
          for(const e of routes[rank]){
            const bucket=levels[e.n]?.get(d);if(!bucket)continue;
            const {list,par}=bucket;
            const t=next(par,lower(list,e.lo[k]));
            if(t<list.length && list[t]<e.hi[k]){j=list[t];par[t]=next(par,t+1);break;}
          }
          if(j<0){path.pop();if(edges.length)edges.pop();continue;}
          edges.push(j);
          if(nm[j]>=0){path.push(nm[j]);continue;}
          for(let z=0;z<path.length;z++){pm[path[z]]=edges[z];nm[edges[z]]=path[z];}
          ++gained;break;
        }
        if(matched+gained>=target)break;
      }
      if(!gained)throw Error("Augmenting-path invariant failed");
      matched+=gained;
    }
    const hall={},counts={},flows={},edgeExamples={};let cover=0;
    const outside=new Int32Array(N.count+1);
    for(let j=0;j<N.count;j++)outside[j+1]=outside[j]+Number(ln[j]<0);
    for(let i=0;i<P.count;i++){
      const k=P.ranks[i];counts[k]??={positive:0,negative:0};counts[k].positive++;
      hall[k]??={positive_reachable:0,negative_neighbors:0};if(lp[i]>=0)hall[k].positive_reachable++;else ++cover;
      if(lp[i]>=0){
        const t=i-P.runs[k][0];
        for(const e of routes[k])if(outside[e.hi[t]]!==outside[e.lo[t]])throw Error("Uncovered bipartite edge");
      }
      const j=pm[i];if(j>=0){
        if(nm[j]!==i||!allowed(k,N.ranks[j],policy)||!within(P.values[i],N.values[j],Math.abs(P.coords[i]-N.coords[j]),R,strict))throw Error("Invalid witness edge");
        const key=k+"->"+N.ranks[j];flows[key]=(flows[key]||0)+1;
        edgeExamples[key]??={positive_center_squared:P.values[i],negative_center_squared:N.values[j]};
      }
    }
    for(let j=0;j<N.count;j++){
      const k=N.ranks[j];counts[k]??={positive:0,negative:0};counts[k].negative++;
      hall[k]??={positive_reachable:0,negative_neighbors:0};if(ln[j]>=0){hall[k].negative_neighbors++;++cover;}
    }
    if(cover!==matched)throw Error("Matching and vertex-cover certificates disagree");
    const weight=2*(P.count+N.count-2*matched)+Math.abs(band.boundary);
    previous=pm;
    return {matched_pairs:matched,absolute_unmatched:weight,rank_counts:counts,matching_by_rank:flows,
      min_vertex_cover:cover,hall_by_rank:hall,example_by_route:edgeExamples,unmatched_positive:P.count-matched,unmatched_negative:N.count-matched};
  }
  // Only distances in the final narrow interval need symbolic radical comparisons.
  function events(low,high) {
    const result=[];
    intervals(high,false);
    P.runs.forEach(([start,end],k)=>{
      for(const e of routes[k]){
        for(let i=start;i<end;i++){
          const a=P.values[i],x=P.coords[i],idx=i-start,l=e.lo[idx],h=e.hi[idx];
          let j=l;
          const outside=j=>!within(a,N.values[j],Math.abs(x-N.coords[j]),low);
          while(j<h&&outside(j))result.push(diff(a,N.values[j++]));
          for(let t=h-1;t>=j&&outside(t);--t)result.push(diff(a,N.values[t]));
        }
      }
    });
    result.sort(compareEdges);
    return result.filter((v,i)=>!i || compareEdges(v,result[i-1])!==0);
  }
  return {solve,events};
}
module.exports={instrument,allowed,SCALE,tickRadius,edgeRadius,scaledSqrtRadius,compareEdges};
