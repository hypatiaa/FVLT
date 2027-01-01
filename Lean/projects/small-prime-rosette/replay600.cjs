const fs=require("fs"),root=require("path").resolve(process.argv[2])+"/";
function extract(f,ranges){let l=fs.readFileSync(root+f,"utf8").split(/\r?\n/);return ranges.map(([a,b])=>l.slice(a-1,b).join("\n")).join("\n")}
const ros=Function('cut', 'let X,M,gears,Q,modes,palette=[],tau=2*Math.PI,zoom=1,$=()=>({value:cut});'+extract("guide.html",[[638,657],[711,719]])+';return {M,Q,modes,phasors}');
const {term,emSpiral}=Function(extract('viewers_latest/zeta_phasor_viewer_v0_6.html',[[132,135],[222,253],[278,285]])+';return {term,emSpiral}')();
const {Q,modes,phasors,M}=ros(12);
let x=0,y=0;for(let k=1;k<=Q;k++){let [u,v]=phasors(k);x+=u;y-=v;if(k===10||k===Q)console.log(k,x/k,y/k)}
let a=[0],b=[0,1],pen=JSON.parse(fs.readFileSync(require("path").join(__dirname,"moves100.json"),"utf8"));
for(let n=1;n<=600;n++){
 let r=ros(n).M;if(n<=100&&r[n]!==pen[n-1])throw Error(n);
 a.push(r[n]-r[n-1]);if(n===1)continue;
 let v=0;for(let d=2;d<=n;d++)if(n%d===0)v-=a[d]*b[n/d];b.push(v);if(v!==1)throw Error(n)
}
for(let t of [14.134725141734694,22.752,32.479]){
 let {xs,ys,tail}=emSpiral(.5,t,600),u=0,v=0;
 for(let n=1;n<600;n++){let [h,j]=term(n,.5,t);u+=b[n]*h;v+=b[n]*j;if(xs[n]!==u||ys[n]!==v)throw Error(n)}
 console.log(t,u,v,tail,Math.hypot(xs[600],ys[600]))
}
