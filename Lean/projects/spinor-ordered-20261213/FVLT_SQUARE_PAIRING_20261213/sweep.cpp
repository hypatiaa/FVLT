#include <array>
#include <vector>
#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <cstdlib>
#include <numeric>
#include <cassert>
using namespace std;
using V=array<int,16>;
using Z=long long;
constexpr int N=500000000;
constexpr int primes[4]={5,7,11,13};
constexpr int d[16]={1,5,7,35,11,55,77,385,13,65,91,455,143,715,1001,5005};
struct Ledger{
 int cnt=0,miss[5]={},ge=0,first=0,extra=0,maxextra=0,maxat=0,when=0,worst=0,sgn=0,firstfree=0,last=0,first3=0,last3=0;
 void add(int x,const int *u,int s,int free){
  cnt++;
  for(int a=0;a<=4;a++)miss[a]+=Z(u[a])*u[a]>x;
  if(Z(u[4])*u[4]>x){if(!first)first=x;last=x;}
  if(Z(u[3])*u[3]>x){if(!first3)first3=x;last3=x;}
  if(free){ge++;if(!firstfree)firstfree=x;}
  int ex=(u[4]-abs(s))/2;
  if(ex){extra++;if(ex>maxextra){maxextra=ex;maxat=x;}}
  if(!when || (__int128)u[4]*u[4]*when>(__int128)worst*worst*x){worst=u[4];when=x;sgn=s;}
 }
 void print(const char* label)const{
  printf("range %s cutoffs %d failures initial/5/7/11/13",label,cnt);
  for(int j:miss)printf(" %d",j);
  printf(" first3 %d last3 %d first4 %d last4 %d worst %d at %d signed %d mixed %d max_extra_pairs %d at %d no_square %d\n",first3,last3,first,last,worst,when,sgn,extra,maxextra,maxat,ge);
 }
};
inline int vertex(int n){
 int i=0;
 for(int p=0;p<4;p++)if(n%primes[p]==0)i|=1<<p;
 return i;
}
inline int len(const V& r){int s=0;for(int x:r)s+=abs(x);return s;}
inline void sweep(V& r,int p){
 for(int i=0;i<16;i++)if(!(i&p)){
  int &a=r[i],&b=r[i+p];
  int c=min(max(0,a),max(0,-b))-min(max(0,b),max(0,-a));
  a-=c;b+=c;
 }
}
void show(const char* label,int x,const V& r){
 printf("%s %d",label,x);for(int n:r)printf(" %d",n);puts("");
}
int main(){
 vector<int8_t> mu(N+1,1);
 {vector<bool> composite(N+1);
 for(int p=2;p<=N;p++)if(!composite[p]){
  for(Z n=p;n<=N;n+=p){mu[n]=-mu[n];composite[n]=true;}
  for(Z n=Z(p)*p;n<=N;n+=Z(p)*p)mu[n]=0;
 }}
 V r{};int direct=0,mass=0,sq=1;
 Ledger all,large,exc,small;
 // The source row index of each signed n is its squarefree 5005-part.
 // Independent validation at checkpoints below uses the inverse cofactor enumeration.
 auto adjust=[&](int n,int inc){
  if(n%2 && n%3 && mu[n]){
   r[vertex(n)]+=inc*mu[n];mass+=inc;direct+=inc*mu[n];return true;
  }
  return false;
 };
 int u[5]={};V v{};
 int save[]={43,720720,1000000,5001000,49999903,68226537,73791943,77774198,100000000,170000000,259573633,500000000};
 int check=0;
 for(int x=1;x<=N;++x){
  bool change=adjust(x,1);
  if(!(x&1))change|=adjust(x/2,-1);
  while(Z(sq)*sq<=x/2 || gcd(sq,30030)!=1)++sq;
  bool none=Z(sq)*sq>x;
  if(change){
   v=r;u[0]=len(r);
   for(int a=0;a<4;a++){sweep(v,1<<a);u[a+1]=len(v);assert(u[a+1]<=u[a]);}
   assert(accumulate(v.begin(),v.end(),0)==direct);
   assert(u[0]<=mass && u[4]>=abs(direct));
  }
  all.add(x,u,direct,none);
  if(x<720720)small.add(x,u,direct,none);
  else large.add(x,u,direct,none);
  if(x>=68226537 && x<=77774198)exc.add(x,u,direct,none);
  if(x==save[check]){
   V test{};
   for(int i=0;i<16;i++){
    for(int m=(x/2)/d[i]+1;m<=x/d[i];m++){
     if(mu[m] && m%2 && m%3 && !vertex(m))test[i]+=mu[m]*mu[d[i]];
    }
   }
   assert(test==r);
   printf("point %d square %d mass %d",x,none?0:sq*sq,mass);
   for(int a:u)printf(" %d",a);
   printf(" signed %d\n",direct);
   show("before",x,r);show("after",x,v);check++;
   fflush(stdout);
  }
 }
 for(auto [name,s]: {pair{"all",all},pair{"below720720",small},pair{"720720to500M",large},pair{"excursion",exc}})s.print(name);
}
