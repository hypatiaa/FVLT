#include <iostream>
#include <vector>
#include <numeric>
#include <algorithm>
#include <cassert>
#include <cstdio>
using namespace std;
int main(){
 int M=501*501*501;
 vector<signed char> m(M+1,1);
 vector<bool> prime(M+1,true);
 for(int p=2;p<=M;p++)if(prime[p]){
   for(int j=p;j<=M;j+=p){m[j]*=-1; prime[j]=false;}
   for(long long j=1LL*p*p;j<=M;j+=1LL*p*p)m[j]=0;
 }
 for(int i=0;i<=M;i+=2)m[i]=0;
 for(int i=0;i<=M;i+=3)m[i]=0;
 cout<<"N,Y,jump,tail,free,internal,neg,pos,net"<<endl;
 int n,y;
 while(scanf("%d,%d,%*s",&n,&y)==2){
   int lo=n/2+1;
   vector<int> mate(n-lo+1),p,q;
   for(int i=lo;i<=n;i++)if(m[i]) (m[i]==1?p:q).push_back(i);
   int k=min(p.size(),q.size()),jump=0;
   for(int i=0;i<k;i++){mate[p[i]-lo]=q[i];mate[q[i]-lo]=p[i];jump=max(jump,abs(p[i]-q[i]));}
   auto &tail=p.size()>q.size()?p:q;
   int width=tail.size()==k?0:tail.back()-tail[k];
   int freeN=0,in=0,neg=0,pos=0;
   for(int b=1;b<=y;b++)if(m[b])for(int a=b/2+1;a<b;a++)if(m[a]&&gcd(a,b)==1){
     int s=n/(2*a)+1;
     for(int d=s+(s%2==0);d<=n/b;d+=2){
       if(!m[d])continue;
       int u=a*d,v=b*d;
       if(!m[u]||!m[v])continue;
       int i=mate[u-lo],j=mate[v-lo];
       if(!i&&!j){freeN++;continue;}
       if(i==v){in++;continue;}
       if(!i||(j&&min(v,j)<min(u,i))){swap(i,j);swap(u,v);}
       if(max(i,v)>1LL*y*gcd(i,v)){
         if(m[i]==m[v])pos++;else neg++;
       }
     }
   }
   cout<<n<<","<<y<<","<<jump<<","<<width<<","<<freeN<<","<<in<<","<<neg<<","<<pos<<","<<2*(pos-neg)<<endl;
 }
}

