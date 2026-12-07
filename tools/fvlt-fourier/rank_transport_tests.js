/* Independent explicit bipartite matching oracle for small arithmetic bands. */
"use strict";
const assert=require("node:assert/strict");
const {run,critical,unrestricted}=require("./rank_transport_worker.js");
const {instrument,edgeRadius,tickRadius,scaledSqrtRadius,compareEdges,SCALE}=require("./rank_transport.js");
const rank=n=>{let k=0;for(let p=2;p*p<=n;++p)if(n%p===0){++k;n/=p;if(n%p===0)return -1;}return k+(n>1?1:0);};
const gcd=(a,b)=>b?gcd(b,a%b):a;
function actual(x){
  const sup=[];for(let q=1;q<=x;q++)if(gcd(q,6)===1&&rank(q)>=0)sup.push(q);
  const plus=[],minus=[],covered=new Set();
  for(let i=0;i+1<sup.length;i+=2){
    const q=sup[i],r=sup[i+1];if(2*q<=x)continue;
    covered.add(q);covered.add(r);const k=rank(q*r/gcd(q,r)**2);
    if(!(k%2))((rank(q)%2?minus:plus)[k]??=[]).push(q*r);
  }
  const boundary=sup.filter(q=>2*q>x&&!covered.has(q)).reduce((s,q)=>s+(-1)**rank(q),0);
  return {plus,minus,boundary};
}
function problem(b,policy){
  const expand=g=>g.flatMap((a,k)=>a.map(v=>[v,k])),p=expand(b.plus),n=expand(b.minus);
  const edges=p.map(([a,k])=>n.map(([v,l],j)=>[j,Math.abs(Math.sqrt(a)-Math.sqrt(v)),l]).filter(([j,d,l])=>
    l===k || k===4&&[2,6].includes(l) || k===8&&(policy>=1&&l===6||policy>=2&&l===10) || k===10&&l===8&&policy===3));
  function weight(d){
    const mates=new Map();
    function augment(i,visited){
      for(const [j,gap] of edges[i])if(gap<=d&&!visited.has(j)){
        visited.add(j);if(!mates.has(j)||augment(mates.get(j),visited)){mates.set(j,i);return true;}
      }
      return false;
    }
    for(let i=0;i<p.length;i++)augment(i,new Set());
    return 2*(p.length+n.length-2*mates.size)+Math.abs(b.boundary);
  }
  const events=[0,...new Set(edges.flat().map(e=>e[1]))].sort((a,b)=>a-b);
  return {weight,events};
}
let cases=0,criticalCases=0;
for(const x of [...Array.from({length:126},(_,i)=>i+1),320,641,1000,1743,3021]){
 for(const policy of [0,1,2,3]){
  const b=actual(x),ref=problem(b,policy),engine=instrument(b,policy);
  for(const d of [0,8,45,x]){
    const r=engine.solve(tickRadius(d*SCALE));
    assert.equal(r.absolute_unmatched,ref.weight(d));assert.equal(r.matched_pairs,r.min_vertex_cover);++cases;
  }
  const scaled=engine.solve(scaledSqrtRadius(x,1151,1000));
  assert.equal(scaled.absolute_unmatched,ref.weight(1.151*Math.sqrt(x)));
  assert.equal(scaled.matched_pairs,scaled.min_vertex_cover);++cases;
  assert.equal(unrestricted(b,policy).absolute_unmatched,ref.weight(Infinity));
  const optimum=critical(engine,b,x,policy,8),budget=Math.floor(Math.sqrt(x));
  let lo=0,hi=ref.events.length;
  while(lo<hi){const mid=(lo+hi)>>>1;if(ref.weight(ref.events[mid])<=budget)hi=mid;else lo=mid+1;}
  if(lo===ref.events.length)assert.equal(optimum.status,"unattainable");
  else{
    const {a,b:v}=optimum.exact_radius;
    assert(Math.abs((Math.sqrt(a)-Math.sqrt(v))-ref.events[lo])<1e-9);
    assert.equal(optimum.minimum_integer_radius,Math.ceil(ref.events[lo]));
    if(optimum.strictly_below)assert(optimum.strictly_below.absolute_unmatched>budget);
  }
  ++criticalCases;
 }
}
assert.equal(compareEdges({a:16,b:4},{a:9,b:1}),0);
assert.equal(compareEdges({a:35,b:3},{a:36,b:3}),-1);
const fixture=run({cutoff:1000,operation:"sqrt_cutoff"});
assert.equal(fixture.optimum.absolute_unmatched,problem(actual(1000),1).weight(Math.sqrt(1000)));

// The symbolic equality is sqrt(32)-sqrt(2) = (3/2)*sqrt(8).
const reverse = {plus:Object.assign([],{10:[2]}),minus:Object.assign([],{8:[32]}),boundary:-1};
const exact = scaledSqrtRadius(8,3,2);
assert.equal(instrument(reverse,2).solve(exact).matched_pairs,0);
assert.equal(instrument(reverse,3).solve(exact).matched_pairs,1);
assert.equal(instrument(reverse,3).solve(exact,true).matched_pairs,0);
assert.equal(instrument(reverse,3).solve(scaledSqrtRadius(8,1499999,1000000)).matched_pairs,0);

const reroute = {plus:Object.assign([],{8:[9],10:[25]}),minus:Object.assign([],{6:[36],8:[49]}),boundary:1};
assert.equal(unrestricted(reroute,3).absolute_unmatched,1);
assert.deepEqual(unrestricted(reroute,3).matching_by_rank,{"8->6":1,"10->8":1});
assert.equal(instrument(reroute,3).solve(tickRadius(8*SCALE)).absolute_unmatched,1);
console.log(JSON.stringify({finite_radius_comparisons:cases,critical_distance_comparisons:criticalCases,result:"PASS"}));
