#include<bits/stdc++.h>
using namespace std;
using z=long long;
// Independent Euler sieve through 403,242,331, including all entries of two new maxima.
int main(){
 const int N=403242331;
 vector<int8_t> mu(N+1,2);
 vector<int> primes;mu[1]=1;
 z v[3]={},peak=0,at=1;
 for(int i=1;i<=N;i++){
 if(i>1){
 if(mu[i]==2){primes.push_back(i);mu[i]=-1;}
 for(int p:primes){if(p>N/i)break;if(i%p==0){mu[p*i]=0;break;}mu[p*i]=-mu[i];}}
 auto add=[&](int j,z s){if(j%2==0||j%3==0)return;
 int a=min(j%9,9-j%9);v[a==1?0:a==2?1:2]+=s*mu[j];};
 add(i,1);if(i%2==0)add(i/2,-1);
 z q=3*(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]);
 if(i>=1000 && q*at>peak*i){peak=q;at=i;}
 if(i==23||i==5240129||i==403232771||i==403242331)cout<<i<<" "<<v[0]<<" "<<v[1]<<" "<<v[2]<<" "<<q<<endl;
 }
 cout<<peak<<"/"<<at<<endl;
}
