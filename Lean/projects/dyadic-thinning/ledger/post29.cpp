#include <cstdio>
#include <vector>
#include <algorithm>
using namespace std;
int main(){
 int N=12546773;
 vector<signed char> m(N+1,1);vector<bool> prime(N+1,true);
 for(int p=2;p<=N;p++)if(prime[p]){
 for(int n=p;n<=N;n+=p){m[n]*=-1;prime[n]=false;}
 if(p<=N/p)for(int n=p*p;n<=N;n+=p*p)m[n]=0;}
 int U[]={1,5,7,11,13,17,19,23,25,29,31,35},v[36]={},c[36]={};
 int f12=0,f6=0,fb=0,fd=0,neg=0; double peak=0;int xp=0;int first=0,fail=0,pc=0;
 for(int x=1;x<=N;x++){
 v[x%36]+=m[x];if(!(x%2))v[x/2%36]-=m[x/2];
 if(x<1000)continue;
 if(false && x%6!=1 && x%6!=5 && x%6!=2 && x%6!=4)continue;
 int V=0,D=0; for(int a:U){V+=v[a];D+=v[a]*v[a];}
 if(x<=200000)pc+=V*V>D;
 f12+=12*D>x; f6+=6*D>x; fd+=D>x;
 for(int u:U){c[u]=0;for(int a:U)c[u]+=v[a]*v[u*a%36];}
 int low=D;for(int a:U)low=min(low,c[a]);
int cost=6*(D+low);fb+=cost>x;neg+=low>=0;
if(1.0*cost/x>peak){peak=1.0*cost/x;xp=x;}
if(min({c[17],c[19],c[35]})>0){
 if(!first){first=x;printf("three %d %d %d %d\n",x,c[17],c[19],c[35]);}if(x<=200000)fail++;}
 if(all_of(U,U+12,[&](int u){return c[u]>0;})){
 printf("all %d V %d D %d\n",x,V,D);for(int a:U)printf("%d %d %d\n",a,v[a],c[a]);break;}
 }
 printf("failures 12D %d 6D %d best %d D %d no-strictly-negative %d peak %.9f at %d\n",f12,f6,fb,fd,neg,peak,xp);printf("census three %d positive aggregate %d\n",fail,pc);
}
