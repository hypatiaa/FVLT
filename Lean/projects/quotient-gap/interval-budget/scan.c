// One representative per contiguous nonempty support slice.
typedef struct {double x,y;} Z;
static inline double sq(Z v){return v.x*v.x+v.y*v.y;}
static inline Z plus(Z a,Z b){return (Z){a.x+b.x,a.y+b.y};}
static inline Z minus(Z a,Z b){return (Z){a.x-b.x,a.y-b.y};}
static inline double min(double a,double b){return a<b?a:b;}
static inline double pos(double a){return a>0?a:0;}
static inline double L(Z x,double e){double l=pos(__builtin_sqrt(sq(x))-e);return l*l;}
typedef struct {Z y[6];double e[6],w[6];} Cell;
static double bound(Cell *p){
 Z a={0},b={0},t[3],u[3];double T=0,M=0,err=0,A=0,B=0;
 for(int i=0;i<6;i++){
  double l=min(p->w[i],__builtin_sqrt(sq(p->y[i]))+p->e[i]);T+=6*l*l;
  err+=p->e[i];M+=p->w[i];
  if(i%2){b=plus(b,p->y[i]);B+=p->w[i];}else{a=plus(a,p->y[i]);A+=p->w[i];}
 }
 double q2=L(minus(a,b),err),q=q2;
 for(int i=0;i<3;i++){
  t[i]=plus(p->y[i],p->y[i+3]);u[i]=i==1?minus(p->y[i+3],p->y[i]):minus(p->y[i],p->y[i+3]);
 }
 for(int i=0;i<3;i++){
  int j=(i+1)%3;double f=p->e[i]+p->e[i+3]+p->e[j]+p->e[j+3];
  q+=L(minus(t[i],t[j]),f)+L(minus(u[i],u[j]),f);
 }
 return min(T-q,M*M-pos(q2-(A-B)*(A-B)));
}
static Z buf[16][1260];
static double inc[3000][8];
static int prev[3000][8],last[1260];
static int mod[16]={6,12,18,36,30,60,90,180,42,84,126,252,210,420,630,1260};
static inline double optimum(double *H){
 double D[16];D[0]=H[0];
 // D(mask) = min path positive cost + H(mask)
 for(int m=1;m<16;m++){
  double best=1e100;
  for(int s=m;s;s&=s-1){int p=m^(s&-s);best=min(best,D[p]+pos(H[m]-H[p]));}
  D[m]=best;
 }
 return D[15]-H[15];
}
long scan(int n,int *x,Z *z,Z *v,double *rad,double *out){
 long count=0;
 for(int q=0;q<1260;q++)last[q]=-1;
 for(int j=0;j<n;j++){
  int r=x[j]%1260,h=last[r];last[r]=j;
  prev[j][0]=h;
  for(int k=1;k<8;k++)prev[j][k]=h<0?-1:prev[h][k-1];
  for(int k=0;k<8;k++){
   int b=k?prev[j][k-1]:j;if(b<0 || x[j]>2*(x[b]-1))break;
   Cell c={0};for(int t=0;t<=k;t++){
    int i=t?prev[j][t-1]:j,s=x[i]/1260%6;
    c.y[s]=plus(c.y[s],v[i]);c.e[s]+=rad[i];c.w[s]+=1./x[i];
   }
   inc[j][k]=bound(&c);
  }
 }
 for(int i=0;i<n;i++){
  double H[16]={0},diag=0,cap=0;
  for(int m=0;m<16;m++)for(int r=0;r<mod[m];r++)buf[m][r]=(Z){0};
  for(int j=i;j<n && x[j]<=2*(x[i]-1);j++){
   count++;diag+=sq(z[j]);
   for(int m=0;m<16;m++){
    Z *p=&buf[m][x[j]%mod[m]];Z w=plus(*p,z[j]);H[m]+=sq(w)-sq(*p);*p=w;
   }
   int k=0;while(k<8 && prev[j][k]>=i)k++;
   if(k==8)return -1;
   cap+=inc[j][k]-(k?inc[prev[j][0]][k-1]:0);
   if(cap< H[15]-1e-8*diag)return -2;
   double fixed=pos(H[0]-H[1])+pos(H[1]-H[3])+pos(H[3]-H[7])+pos(H[7]-H[15]);
   double best=optimum(H);
   if(best>fixed+1e-8*diag || best+cap<H[0]-1e-8*diag)return -3;
   double val[]={H[0],H[15],cap,fixed,best,fixed+cap,best+cap,best+H[15],H[0]/diag,cap/diag,(fixed+cap)/diag,(best+cap)/diag};
   for(int m=0;m<12;m++){
    double *o=out+10*m;
    if(val[m]>o[0]){o[0]=val[m];o[1]=x[i]-1;o[2]=x[j];o[3]=diag;o[4]=H[0];o[5]=H[15];o[6]=cap;o[7]=fixed;o[8]=best;o[9]=j-i+1;}
   }
  }
 }
 return count;
}
