#include <iostream>
#include <vector>
#include <numeric>
#include <cassert>
using namespace std;
int main(){
 const int m=800000;
 vector<int> mu(m+1,1);
 vector<bool> pr(m+1,true);
 for(int p=2;p<=m;p++)if(pr[p]){
    for(int a=p;a<=m;a+=p){mu[a]*=-1;if(a!=p)pr[a]=false;}
    for(long long a=1LL*p*p;a<=m;a+=1LL*p*p)mu[a]=0;
 }
 for(int i=0;i<=m;i+=2)mu[i]=0;
 for(int i=0;i<=m;i+=3)mu[i]=0;
 cout<<"N,Y,L,Q,V,P,H,flipped_H\n";
 for(int n:{100000,200000,400000,800000}){
    long long L=0,Q=0,V=0,P=0;
    for(int a=n/2+1;a<=n;a++){Q+=mu[a]*mu[a];V+=mu[a];P+=pr[a];}
    for(int b=1;b<=12000;b++){
      if(mu[b])for(int a=b/2+1;a<b;a++){
        if(!mu[a]||gcd(a,b)!=1)continue;
        int s=n/(2*a)+1;
        for(int d=s+(s%2==0);d<=n/b;d+=2){
          int q=a*d,r=b*d;
          if(!mu[q]||!mu[r])continue;
          assert(!pr[q]&&!pr[r]);
          L+=2*mu[q]*mu[r];
        }
      }
      if(b>=8000)cout<<n<<","<<b<<","<<L<<","<<Q<<","<<V<<","<<P<<","<<V*V-Q-L<<","<<(V+2*P)*(V+2*P)-Q-L<<"\n";
    }
 }
}
