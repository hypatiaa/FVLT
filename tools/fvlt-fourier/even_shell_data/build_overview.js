// Build the offline viewer's min/max envelope from every recorded cutoff.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),zlib=require("node:zlib");
const base=__dirname,read=n=>fs.readFileSync(path.join(base,n));
const doc=JSON.parse(read("EXCURSION_FIXTURES.json"));
const overview={start:doc.start_cutoff,end:doc.end_cutoff,series:{},landmarks:doc.optimal_square_root_checkpoints};
for(const row of doc.traces){
  const packed=read(row.file);
  if(crypto.createHash("sha256").update(packed).digest("hex")!==row.sha256)throw Error("Trace digest mismatch");
  const bytes=zlib.gunzipSync(packed);
  if(bytes.length+1!==doc.number_of_cutoffs)throw Error("Wrong trace length");
  let {positive:p,negative:n,matched:k,boundary:b}=row.start_state,failures=0;
  const bins=Array.from({length:256},()=>[Infinity,-Infinity,Infinity,-Infinity]);
  for(let i=0;i<=bytes.length;i++){
    if(i){const c=bytes[i-1];p+=c%3-1;n+=Math.floor(c/3)%3-1;k+=Math.floor(c/9)%3-1;b=Math.floor(c/27)-2;}
    const x=doc.start_cutoff+i,abs=2*(p+n-2*k)+Math.abs(b),s=2*(p-n)+b,root=Math.sqrt(x);
    if(abs*abs>x)++failures;
    const v=bins[Math.floor(i*256/doc.number_of_cutoffs)];
    v[0]=Math.min(v[0],s/root);v[1]=Math.max(v[1],s/root);
    v[2]=Math.min(v[2],abs/root);v[3]=Math.max(v[3],abs/root);
  }
  if(failures!==doc.radius_summaries.find(s=>s.radius===row.radius).failures)throw Error("All-cutoff replay failed");
  overview.series[row.radius]=bins.map(v=>v.map(z=>+z.toFixed(5)));
}
fs.writeFileSync(path.join(base,"overview.js"),"const shellOverview="+JSON.stringify(overview)+";\n");
