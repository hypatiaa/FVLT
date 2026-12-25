#include <cstdio>
#include <vector>
#include <algorithm>
using namespace std;
using Z=long long;
int main(){
 const int N=100000000;
 vector<signed char> m(N+1,1);vector<bool> prime(N+1,true);
 for(int p=2;p<=N;p++)if(prime[p]){
 for(int n=p;n<=N;n+=p){m[n]*=-1;prime[n]=false;}
 if(p<=N/p)for(int n=p*p;n<=N;n+=p*p)m[n]=0;}
 int U[]={1,5,7,11,13,17,19,23,25,29,31,35};
 Z v[36]={},c[36]={},worst=0;int wx=1,b=0,g=0,h=0;
 for(int x=1;x<=N;x++){
 v[x%36]+=m[x];if(!(x%2))v[x/2%36]-=m[x/2];
 if(x<=30000000)continue;
 if(x==30000001||x%6==1||x%6==5||x%6==2||x%6==4){
 for(int u:U){c[u]=0;for(int a:U)c[u]+=v[a]*v[u*a%36];}}
 Z low=c[1];for(int u:U)low=min(low,c[u]);
 Z cost=6*(c[1]+low);
 b+=cost>x;g+=6*c[1]>x;h+=3*(c[1]+c[17]+c[19]+c[35])>x;
 if(cost*wx>worst*x){worst=cost;wx=x;}
 if(x%10000000==0){printf("%d,%d,%d,%d,%lld,%d\n",x,b,g,h,worst,wx);b=g=h=0;worst=0;wx=1;}}
}
