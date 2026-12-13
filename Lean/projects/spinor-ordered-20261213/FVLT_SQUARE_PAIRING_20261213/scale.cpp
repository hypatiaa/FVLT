// Standalone exact hyperbola recurrence on integers coprime to 30030.
// Sparse large-cutoff control, independent of the two exhaustive sweeps.
#include <array>
#include <numeric>
#include <algorithm>
#include <vector>
#include <cmath>
#include <cstdio>
#include <cassert>
#include <unordered_map>
using namespace std;
using Z=long long;
constexpr int B=30030,N=20000000;
int cnt[B+1],P[N+1];
vector<int> wheel;
unordered_map<Z,Z> cache;
Z units(Z x){return x/B*cnt[B]+cnt[x%B];}
void init(){
 for(int i=1;i<=B;i++)cnt[i]=cnt[i-1]+(gcd(i,B)==1);
 vector<signed char> mu(N+1,1);
 vector<bool> seen(N+1);
 for(int p=2;p<=N;p++)if(!seen[p]){
  for(Z j=p;j<=N;j+=p){seen[j]=true;mu[j]=-mu[j];}
  for(Z j=Z(p)*p;j<=N;j+=Z(p)*p)mu[j]=0;
 }
 for(int i=1;i<=N;i++){
  bool unit=cnt[(i-1)%B+1]!=cnt[(i-1)%B];
  if(unit && i<=1000000)wheel.push_back(i);
  P[i]=P[i-1]+(unit?mu[i]:0);
 }
}
Z M(Z n){
 if(n<=N)return P[n];
 auto it=cache.find(n);if(it!=cache.end())return it->second;
 // Sum over k>=2 prime to B of M(floor(n/k)). Small k individually,
 // remaining k grouped by common quotient q up to floor(n/(t+1)).
 Z t=sqrt((double)n),s=1;
 assert(t*t<=n&&(t+1)*(t+1)>n&&t<=1000000);
 for(int k:wheel){if(k>t)break;if(k>1)s-=M(n/k);}
 Z last=n/(t+1),prev=units(t);
 for(Z q=last;q>=1;q--){
  Z next=units(n/q);
  s-=(next-prev)*P[q];
  prev=next;
 }
 return cache[n]=s;
}
using A=array<Z,16>;
Z mass(const A&a){Z s=0;for(Z v:a)s+=abs(v);return s;}
void reduce_axis(A&a,int h){
 for(int i=0;i<16;i++)if(!(i&h)){
  Z &x=a[i],&y=a[i+h];
  if((x<0)==(y<0))continue;
  if(abs(x)>abs(y)){x+=y;y=0;}else{y+=x;x=0;}
 }
}
bool test(Z x,bool probe=false){
 constexpr int d[16]={1,5,7,35,11,55,77,385,13,65,91,455,143,715,1001,5005};
 A a{};for(int i=0;i<16;i++)a[i]=(__builtin_parity(i)?-1:1)*(M(x/d[i])-M(x/(2*d[i])));
 Z v=accumulate(a.begin(),a.end(),0LL),g=0,u[5];
 A initial=a;
 u[0]=mass(a);
 for(int j=1;j<=4;j++){
  reduce_axis(a,1<<(j-1));u[j]=mass(a);assert(u[j]<=u[j-1]);
  if(j==2)for(int i=0;i<16;i+=4)g+=abs(accumulate(a.begin()+i,a.begin()+i+4,0LL));
 }
 assert(accumulate(a.begin(),a.end(),0LL)==v&&u[2]>=g&&g>=abs(v));
 if(probe&&u[2]==g)return false;
 printf("X %lld rows",x);for(Z z:initial)printf(" %lld",z);puts("");
 printf("V %lld U %lld %lld %lld %lld %lld D %lld U4/sqrt %.8f\n",v,u[0],u[1],u[2],u[3],u[4],(u[2]-g)/2,u[4]/sqrt((double)x));fflush(stdout);
 return u[2]>g;
}
int main(){
 init();
 for(Z x:{720720LL,73791943LL,259573633LL,390347126LL,500000000LL})test(x);
 for(Z m=1000000000;m<=1000000000000LL;m*=10)
  for(Z j:{1,2,5})if(m*j<=1000000000000LL)test(m*j);
 puts("First D>0 on grid X=500000000+250000000*j, 1<=j<=400");
 for(Z j=1;j<=400;++j)if(test(500000000+250000000*j,true))return 0;
 puts("None on grid");
}
