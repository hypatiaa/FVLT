"use strict";
const shell=require("./even_shell.js");
const {instrument,SCALE,tickRadius,edgeRadius}=require("./rank_transport.js");

function unrestricted(band,policy) {
  const p=Array.from({length:32},(_,k)=>band.plus[k]?.length||0);
  const n=Array.from({length:32},(_,k)=>band.minus[k]?.length||0);
  const signed_excess={},matching_by_rank={};
  function pair(i,j){const k=Math.min(p[i],n[j]);if(k){matching_by_rank[i+"->"+j]=k;p[i]-=k;n[j]-=k;}}
  for(let i=0;i<p.length;i++){if(p[i]||n[i])signed_excess[i]=p[i]-n[i];pair(i,i);}
  pair(4,2);
  if(policy===2)pair(8,10);
  pair(4,6);
  if(policy>=1)pair(8,6);
  return {signed_excess,matching_by_rank,absolute_unmatched:2*(p.reduce((a,b)=>a+b)+n.reduce((a,b)=>a+b))+Math.abs(band.boundary)};
}
function critical(engine,band,cutoff,policy,hint) {
  const base=unrestricted(band,policy),budget=Math.floor(Math.sqrt(cutoff));
  if(base.absolute_unmatched>budget)return {status:"unattainable",best_absolute_unmatched:base.absolute_unmatched};
  const count=groups=>groups.reduce((s,g)=>s+g.length,0);
  const needed=Math.max(0,Math.ceil((2*(count(band.plus)+count(band.minus))+Math.abs(band.boundary)-budget)/4));
  if(!needed)return {status:"attained",minimum_integer_radius:0,exact_radius:{a:0,b:0},required_pairs:0,at:engine.solve(tickRadius(0))};
  const passes=r=>{const v=engine.solve(r,false,needed);return v.feasible===true||v.matched_pairs>=needed;};
  let lo=0,hi=Math.min(cutoff,Math.max(1,hint)),step=Math.max(1,Math.ceil(hi/16));
  // Distinct disjoint squarefree pairs cannot have the same center here: their endpoint intervals are ordered and disjoint.
  if(passes(tickRadius(hi*SCALE))){
    while(hi>1){
      const probe=Math.max(0,hi-step);if(!probe || !passes(tickRadius(probe*SCALE))){lo=probe;break;}
      hi=probe;step*=2;
    }
  } else {
    lo=hi;
    do{hi=Math.min(cutoff,lo+step);if(passes(tickRadius(hi*SCALE)))break;
      if(hi===cutoff)throw Error("Unrestricted capacity inconsistency");lo=hi;step*=2;
    }while(true);
  }
  while(hi-lo>1){const mid=Math.floor((hi+lo)/2);if(passes(tickRadius(mid*SCALE)))hi=mid;else lo=mid;}
  const edges=engine.events(tickRadius(lo*SCALE),tickRadius(hi*SCALE));
  if(!edges.length)throw Error("Missing bottleneck distance");
  let l=0,h=edges.length-1;
  while(l<h){const m=(l+h)>>>1,r=edges[m];if(passes(edgeRadius(r.a,r.b)))h=m;else l=m+1;}
  const {a,b}=edges[l],R=edgeRadius(a,b);
  const at=engine.solve(R),below=engine.solve(R,true);
  if(at.matched_pairs<needed||below.matched_pairs>=needed)throw Error("Critical-distance certificate failed");
  return {status:"attained",minimum_integer_radius:hi,exact_radius:{a,b,formula:"sqrt(a)-sqrt(b)"},
    threshold_edge:band.shellAt?[band.shellAt(a),band.shellAt(b)]:undefined,
    approximate_radius:(a-b)/(Math.sqrt(a)+Math.sqrt(b)),required_pairs:needed,at,strictly_below:below};
}
function run({cutoff=73791943,policy=1,radius=9000,operation="radius"}={}){
  for(const [v,lo,hi] of [[cutoff,1,80000000],[policy,0,2],[radius,0,80000000]])if(!Number.isSafeInteger(v)||v<lo||v>hi)throw Error("Invalid integer input");
  if(!["radius","critical","unrestricted","sqrt_cutoff"].includes(operation))throw Error("Unknown operation");
  const band=shell().rankedBand(cutoff),base=unrestricted(band,policy);
  const out={cutoff,policy,operation,boundary:band.boundary,signed_remainder:band.signed_remainder,sqrt_budget_floor:Math.floor(Math.sqrt(cutoff)),unrestricted:base};
  if(operation==="unrestricted")return out;
  const e=instrument(band,policy);
  if(operation==="critical")out.critical=critical(e,band,cutoff,policy,radius);
  else{out.radius=operation==="sqrt_cutoff"?"sqrt(X)":radius;
    out.optimum=e.solve(operation==="sqrt_cutoff"?edgeRadius(cutoff,0):tickRadius(radius*SCALE));
    out.within_sqrt=out.optimum.absolute_unmatched<=out.sqrt_budget_floor;}
  return out;
}
module.exports={run,critical,unrestricted};
if(require.main===module){
  try{console.log(JSON.stringify(run(JSON.parse(require("node:fs").readFileSync(0,"utf8")))));}
  catch(e){console.error(e.message);process.exitCode=1;}
}
