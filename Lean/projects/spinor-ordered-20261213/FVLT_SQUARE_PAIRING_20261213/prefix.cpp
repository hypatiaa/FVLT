#include <algorithm>
#include <array>
#include <vector>
#include <numeric>
#include <cassert>
#include <cstdio>
#include <cstdlib>
using namespace std;
constexpr int N=500000000;
constexpr int D[16]={1,5,7,35,11,55,77,385,13,65,91,455,143,715,1001,5005};
inline int idx(int x){return (x+5)/6+(x+1)/6;}
using A=array<int,16>; using L=long long;
struct Rec {
 int fails=0, first=0,last=0,wx=0,wu=0,bx=0,bu=0;
 void add(int x,int u){
  if(L(u)*u>x){if(!first)first=x;last=x;fails++;}
  if(x>=720720&&(!wx||(__int128)u*u*wx>(__int128)wu*wu*x)){wx=x;wu=u;}
  if(x>=68226537&&x<=77774198&&(!bx||(__int128)u*u*bx>(__int128)bu*bu*x)){bx=x;bu=u;}
 }
 void report(const char* name){printf("%s fails %d first %d last %d worst_from_720720 %d at %d worst_excursion %d at %d\n",name,fails,first,last,wu,wx,bu,bx);}
};
int mass(const A&a){int m=0;for(int z:a)m+=abs(z);return m;}
void axis(A&a,int h){
 for(int j=0;j<16;j+=2*h)for(int k=j;k<j+h;k++){
  int& x=a[k];int& y=a[k+h];
  if((x<0)==(y<0))continue;
  if(abs(x)>abs(y)){x+=y;y=0;}else{y+=x;x=0;}
 }
}
int main(){
 // Divisor inversion on the monoid prime to 30030. No prime sieve.
 vector<int>P(idx(N)+1);
 P[1]=1;
 for(int m=1;m<=N;++m){
  if(!((m%6==1||m%6==5)&&m%5&&m%7&&m%11&&m%13))continue;
  int s=P[idx(m)];assert(abs(s)<=1);
  if(!s)continue;
  for(int t=5;t<=N/m;t+=6){
   if(t%5&&t%7&&t%11&&t%13)P[idx(m*t)]-=s;
   if(t+2<=N/m&&(t+2)%5&&(t+2)%7&&(t+2)%11&&(t+2)%13)P[idx(m*(t+2))]-=s;
  }
 }
 partial_sum(P.begin(),P.end(),P.begin());
 Rec r[5],lower,gap;int mixed=0,maxgap=0,gapx=0;
 int u[5]={},cost=0,def=0;
 for(int x=1;x<=N;x++){
  if(x%3&&x%4){
   A a;
   for(int i=0;i<16;i++){
    int t=x/D[i]; int m=P[idx(t)]-P[idx(t/2)];
    a[i]=__builtin_parity(i)?-m:m;
   }
   int net=accumulate(a.begin(),a.end(),0);
   u[0]=mass(a);
   axis(a,1);u[1]=mass(a);
   axis(a,2);u[2]=mass(a);
   cost=0;
   for(int j=0;j<16;j+=4)cost+=abs(a[j]+a[j+1]+a[j+2]+a[j+3]);
   def=(u[2]-cost)/2;
   if(def>maxgap){maxgap=def;gapx=x;}
   axis(a,4);u[3]=mass(a);
   axis(a,8);u[4]=mass(a);
   assert(net==accumulate(a.begin(),a.end(),0)&&def>=0);
   if(x==79||x==143||x==720719||x==73791943||x==390347126||x==179914391||x==720720)
    printf("check %d signed %d U2 %d grouped %d lost_pairs %d U4 %d\n",x,net,u[2],cost,def,u[4]);
  }
  for(int i=0;i<5;i++)r[i].add(x,u[i]);
  lower.add(x,cost);gap.add(x,2*def);mixed+=def>0;
 }
 for(int i=0;i<5;i++){printf("stage %d ",i);r[i].report("U");}
 lower.report("grouped");gap.report("2*defect");
 printf("U2 strictly looser on %d cutoffs max extra pairs %d at %d\n",mixed,maxgap,gapx);
 assert(r[0].fails==499999953&&r[1].fails==4366360&&r[2].fails==17152&&r[3].fails==210&&r[4].fails==83);
}
