/* Run with node even_shell_tests.js [path-to-Scout-tsv]. */
"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const engine=require("./even_shell.js")();
function mu(n) {
  let sign=1;
  for(let p=2;p*p<=n;p++) if(n%p===0){n/=p;sign=-sign;if(n%p===0)return 0;}
  return n>1?-sign:sign;
}
// Independent maximum bipartite matching on small bands; squared centers are nonsquares
// for disjoint squarefree endpoints, so distinct small centers cannot differ by an integer.
function maximum(plus,minus,d) {
  const match=new Map();
  function add(i,seen){
    for(let j=0;j<minus.length;j++) if(!seen.has(j)&&Math.abs(plus[i]-minus[j])<=d){
      seen.add(j);if(!match.has(j)||add(match.get(j),seen)){match.set(j,i);return true;}
    }return false;
  }
  for(let i=0;i<plus.length;i++)add(i,new Set());
  return match.size;
}
engine.prepare(320);
const list=Array.from({length:320},(_,i)=>i+1).filter(n=>n%2&&n%3&&mu(n));
let small=0,checkpoints=0,groups=0;
for(let x=1;x<=320;x++){
  const band=list.filter(n=>2*n>x && n<=x),signed=band.reduce((sum,n)=>sum+mu(n),0);
  const plus=[],minus=[];
  for(let i=0;i+1<list.length;i+=2){
    const a=list[i],b=list[i+1];
    if(2*a>x&&b<=x&&mu(a)===mu(b))(mu(a)===1?plus:minus).push(Math.sqrt(a*b));
  }
  for(const d of [0,3,17,x])for(const mode of ["fixed","optimal"]){
    const s=engine.read({cutoff:x,radius:d,mode,limit:100});
    assert.deepEqual([s.positive,s.negative,s.signed_remainder],[plus.length,minus.length,signed]);
    const seen=new Set();
    for(const row of s.examples){
      for(const [name,sign] of [["positive",1],["negative",-1]]){
        const t=row[name];assert(mu(t.q)===sign&&mu(t.r)===sign&&band.includes(t.q)&&band.includes(t.r));
        for(const n of [t.q,t.r]){assert(!seen.has(n));seen.add(n);}
        assert.equal(t.q*t.r,t.center_squared);assert.equal(t.gcd*t.gcd*t.kernel,t.center_squared);
      }
      assert(Math.abs(Math.sqrt(row.positive.center_squared)-Math.sqrt(row.negative.center_squared))<=d);
    }
    assert.equal(s.unmatched.positive.count,s.positive-s.paired_shell_pairs);
    assert.equal(s.unmatched.negative.count,s.negative-s.paired_shell_pairs);
    if(mode==="optimal")assert.equal(s.paired_shell_pairs,maximum(plus,minus,d));
    assert.equal(s.absolute_unmatched,2*(s.positive+s.negative-2*s.paired_shell_pairs)+Math.abs(s.boundary));
    small++;
  }
}
assert(engine.close(4,16,2));assert(!engine.close(4,17,2));
const rows=fs.readFileSync(process.argv[2]||path.join(__dirname,"even_shell_scout.tsv"),"utf8").trim().split(/\r?\n/).map(l=>l.split("\t"));
engine.prepare(77774198);
for(const [tag,...cells] of rows){
  if(tag==="point"){
    const [radius,cutoff,v,p,n,b,f,fw,o,ow]=cells.map(Number);
    for(const [mode,k,u] of [["fixed",f,fw],["optimal",o,ow]]){
      const s=engine.read({cutoff,radius,mode,limit:0});
      assert.deepEqual([s.signed_remainder,s.positive,s.negative,s.boundary,s.paired_shell_pairs,s.absolute_unmatched],[v,p,n,b,k,u]);
      checkpoints++;
    }
  }
  if(tag==="optimal_root"){
    const [cutoff,weight,minimum,at,below]=cells.map(Number);
    for(const [args,expected] of [[{radius_mode:"sqrt_cutoff"},weight],[{radius:minimum},at],[{radius:minimum-1},below]]){
      assert.equal(engine.read({cutoff,mode:"optimal",limit:0,...args}).absolute_unmatched,expected);
    }
  }
  if(tag==="stratum_point"){
    const [key,x,value,bins]=cells,stratum=({primitive_kernel:"kernel",primitive_rank:"rank"})[key]||key;
    const s=engine.read({cutoff:+x,radius:12288,limit:0,stratum});
    assert.deepEqual([s.groups.absolute_unmatched,s.groups.groups],[+value,+bins]);groups++;
  }
}
const q=engine.read({cutoff:73791943,radius:12288,mode:"optimal",gap:4,limit:3});
assert(q.examples.length===3&&q.examples.every(e=>e.negative.gap===4||e.positive.gap===4));
const next=engine.read({cutoff:73791943,radius:12288,mode:"optimal",gap:4,offset:1,limit:1});
assert.deepEqual(next.examples[0],q.examples[1]);assert.equal(q.filtered_pairs,next.filtered_pairs);
console.log(JSON.stringify({small,scout_matching_results:checkpoints,scout_strata:groups,status:"pass"}));
