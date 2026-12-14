/* Exact finite even-shell matching. Shared by the viewer and the MCP worker. */
function shellInstrument() {
  "use strict";
  const MAX_X = 80000000; // Products of two endpoints stay below Number.MAX_SAFE_INTEGER.
  let cached;
  function integer(name, value, min, max) {
    if (!Number.isSafeInteger(value) || value < min || value > max)
      throw new Error(name + " must be an integer from " + min + " to " + max);
    return value;
  }
  function gcd(a, b) { while (b) [a,b] = [b,a%b]; return a; }
  function shellList(limit) {
    let size = Math.max(16, Math.ceil(limit/24));
    return {q:new Uint32Array(size), r:new Uint32Array(size), length:0,
      add(q,r) {
        if (this.length === this.q.length) {
          size *= 2;
          for (const key of ["q","r"]) {
            const array = new Uint32Array(size); array.set(this[key]); this[key] = array;
          }
        }
        this.q[this.length] = q; this.r[this.length++] = r;
      }};
  }
  function build(limit) {
    const flags = new Uint8Array(limit+1);
    // Low bits count distinct primes. 128 means square-divisible; 64 marks a pair's first row.
    for (let p=2; p<=limit; ++p) {
      if (flags[p]) continue;
      for (let k=p; k<=limit; k+=p) ++flags[k];
      const square = p*p;
      for (let k=square; k<=limit; k+=square) flags[k] |= 128;
    }
    const plus=shellList(limit), minus=shellList(limit);
    let first=0;
    for (let q=1,step=4; q<=limit; q+=step,step=6-step) {
      if (flags[q]&128) continue;
      if (!first) { first=q; flags[q]|=64; continue; }
      if (q < 2*first && ((flags[q]^flags[first])&1) === 0)
        ((flags[q]&1) ? minus : plus).add(first,q);
      first=0;
    }
    return {limit,flags,plus,minus};
  }
  function upper(array, n, x) {
    let lo=0, hi=n;
    while (lo<hi) {const mid=(lo+hi)>>>1; if (array[mid]<=x) lo=mid+1; else hi=mid;}
    return lo;
  }
  function closeSquared(a,b,square) {
    // b-a <= d² + 2d√a after placing the smaller squared center first.
    if (a>b) [a,b]=[b,a];
    const excess=b-a-square;
    if (excess<=0) return true;
    return BigInt(excess)**2n <= 4n*BigInt(square)*BigInt(a);
  }
  function read(args={}) {
    const {cutoff=73791943,radius=12288,mode="fixed",offset=0,limit=8,
      gcd_value,gap,kernel,rank,stratum="none",radius_mode="integer"}=args;
    integer("cutoff",cutoff,1,MAX_X); integer("radius",radius,0,MAX_X);
    integer("offset",offset,0,MAX_X); integer("limit",limit,0,100);
    for (const [key,val,min,max] of [["gcd_value",gcd_value,1,MAX_X],["gap",gap,1,MAX_X],
      ["kernel",kernel,1,MAX_X**2],["rank",rank,0,32]])
      if (val!==undefined) integer(key,val,min,max);
    if (!["fixed","optimal"].includes(mode)) throw new Error("Unknown matching mode");
    if (!["integer","sqrt_cutoff"].includes(radius_mode)) throw new Error("Unknown radius mode");
    const radiusSquared=radius_mode==="integer"?radius*radius:cutoff;
    const wholeRadius=radius_mode==="integer"?radius:Math.floor(Math.sqrt(cutoff));
    if (!["none","gcd","gap","kernel","rank","total_rank"].includes(stratum)) throw new Error("Unknown shell stratum");
    if (!cached || cached.limit<cutoff) cached=build(cutoff);
    const {flags,plus,minus}=cached, half=Math.floor(cutoff/2);
    const window=s=>[upper(s.q,s.length,half),upper(s.r,s.length,cutoff)];
    const [p0,p1]=window(plus), [n0,n1]=window(minus);
    const supported=q=>q%2 && q%3 && !(flags[q]&128);
    let left=half+1,right=cutoff;
    while (left<=right && !supported(left)) ++left;
    while (left<=right && !supported(right)) --right;
    const boundaries=[];
    if (left<=right) {
      if (!(flags[left]&64)) boundaries.push(left);
      if (flags[right]&64) boundaries.push(right);
    }
    const boundary=boundaries.reduce((s,q)=>s+((flags[q]&1)?-1:1),0);
    function details(q,r) {
      const g=gcd(q,r);
      return {q,r,center_squared:q*r,gcd:g,gap:r-q,kernel:(q/g)*(r/g),
        rank:(flags[q]&31)+(flags[r]&31)-2*(flags[g]&31),total_rank:(flags[q]&31)+(flags[r]&31)};
    }
    const filtered=[gcd_value,gap,kernel,rank].some(v=>v!==undefined);
    const accepts=s=>(gcd_value===undefined||s.gcd===gcd_value) &&
      (gap===undefined||s.gap===gap) && (kernel===undefined||s.kernel===kernel) &&
      (rank===undefined||s.rank===rank);
    let p=mode==="fixed"?0:p0, n=mode==="fixed"?0:n0;
    let pairs=0, hits=0;
    const examples=[];
    const unmatched={positive:{count:0,examples:[]},negative:{count:0,examples:[]}};
    function unpaid(list,i,start,side) {
      if (i<start) return;
      const bucket=unmatched[side];
      if (!filtered && (bucket.count<offset || bucket.examples.length>=limit)) {++bucket.count;return;}
      const s=details(list.q[i],list.r[i]);
      if (!accepts(s)) return;
      if (bucket.count>=offset && bucket.examples.length<limit) bucket.examples.push(s);
      ++bucket.count;
    }
    while (p<p1 && n<n1) {
      const a=plus.q[p], b=plus.r[p], c=minus.q[n], d=minus.r[n];
      // Both centers lie inside their integer endpoint intervals; use these bounds first.
      const near = Math.max(b-c,d-a)<=wholeRadius ||
        (Math.max(a-d,c-b)<=wholeRadius && closeSquared(a*b,c*d,radiusSquared));
      if (!near) {
        if (a<c) unpaid(plus,p++,p0,"positive"); else unpaid(minus,n++,n0,"negative");
        continue;
      }
      if (p>=p0 && n>=n0) {
        ++pairs;
        if (filtered || (hits>=offset && examples.length<limit)) {
          const positive=details(a,b),negative=details(c,d);
          if (!filtered || accepts(positive) || accepts(negative)) {
            if (hits>=offset && examples.length<limit) examples.push({positive,negative});
            ++hits;
          }
        } else ++hits;
      } else {
        unpaid(plus,p,p0,"positive"); unpaid(minus,n,n0,"negative");
      }
      ++p; ++n;
    }
    while (p<p1) unpaid(plus,p++,p0,"positive");
    while (n<n1) unpaid(minus,n++,n0,"negative");
    const positive=p1-p0,negative=n1-n0;
    const signed=2*(positive-negative)+boundary;
    const absolute=2*(positive+negative-2*pairs)+Math.abs(boundary);
    let groups=null;
    if (stratum!=="none") {
      const balances=new Map();
      for (const [s,start,end,sign] of [[plus,p0,p1,1],[minus,n0,n1,-1]]) {
        for (let i=start;i<end;i++) {
          const key=details(s.q[i],s.r[i])[stratum];
          balances.set(key,(balances.get(key)||0)+sign);
        }
      }
      let weight=Math.abs(boundary), seen=0;
      const sample=[];
      for (const [key,delta] of balances) {
        weight+=2*Math.abs(delta);
        if (seen++>=offset && sample.length<limit) sample.push({key,signed_weight:2*delta});
      }
      groups={stratum,groups:balances.size,absolute_unmatched:weight,sample};
    }
    return {cutoff,radius:radius_mode==="integer"?radius:"√X",radius_squared:radiusSquared,mode,positive,negative,paired_shell_pairs:pairs,boundary_rows:boundaries,
      boundary,signed_remainder:signed,absolute_unmatched:absolute,within_sqrt:absolute**2<=cutoff,
      sqrt_reference:Math.sqrt(cutoff),filtered_pairs:hits,unmatched,groups,offset,examples};
  }
  function rankedBand(cutoff) {
    integer("cutoff",cutoff,1,MAX_X);
    if (!cached || cached.limit<cutoff) cached=build(cutoff);
    const {plus,minus,flags}=cached, half=Math.floor(cutoff/2);
    function side(list) {
      const groups=[];
      const start=upper(list.q,list.length,half),end=upper(list.r,list.length,cutoff);
      for (let i=start;i<end;i++) {
        const q=list.q[i],r=list.r[i],g=gcd(q,r);
        const k=(flags[q]&31)+(flags[r]&31)-2*(flags[g]&31);
        (groups[k]??=[]).push(q*r);
      }
      return groups;
    }
    // Get boundary and signed band from the same global pairing as the existing tool.
    const {boundary,signed_remainder}=read({cutoff,radius:0,mode:"optimal",limit:0});
    function shellAt(product) {
      for(const [list,sign] of [[plus,1],[minus,-1]]){
        let lo=0,hi=list.length;
        while(lo<hi){
          const mid=(lo+hi)>>>1;
          if(list.q[mid]*list.r[mid]<product)lo=mid+1;else hi=mid;
        }
        if(lo===list.length)continue;
        const q=list.q[lo],r=list.r[lo];
        if(q*r===product && q>half && r<=cutoff){
          const g=gcd(q,r);
          return {q,r,sign,primitive_rank:(flags[q]&31)+(flags[r]&31)-2*(flags[g]&31),center_squared:product};
        }
      }
      throw Error("Unknown shell center");
    }
    return {plus:side(plus),minus:side(minus),boundary,signed_remainder,shellAt};
  }
  return {read,rankedBand,close:(a,b,d)=>closeSquared(a,b,d*d),prepare(limit) {
    integer("cutoff",limit,1,MAX_X);
    if (!cached || cached.limit<limit) cached=build(limit);
  }};
}
if (typeof module!=="undefined" && module.exports) {
  module.exports=shellInstrument;
  if (require.main===module) {
    try {console.log(JSON.stringify(shellInstrument().read(JSON.parse(require("fs").readFileSync(0,"utf8")))));}
    catch(e) {console.error(e.message);process.exitCode=1;}
  }
}
