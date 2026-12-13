// Independent control via ordinary Mertens sums and 30030-smooth factors.
#include <cstdio>
#include <vector>
#include <map>
#include <cassert>
using namespace std;
using Z=long long;
constexpr int N=10000000;
int prefix[N+1];
map<Z,Z> memo;
Z mertens(Z n){
 if(n<=N)return prefix[n];
 auto it=memo.find(n);if(it!=memo.end())return it->second;
 Z v=1;
 for(Z i=2,j;i<=n;i=j+1){
  Z q=n/i;j=n/q;
  v-=(j-i+1)*mertens(q);
 }
 return memo[n]=v;
}
Z sift(Z n,int k){
 if(!k)return mertens(n)-mertens(n/2);
 constexpr int p[6]={2,3,5,7,11,13};
 Z r=0;
 for(;n;n/=p[k-1])r+=sift(n,k-1);
 return r;
}
int main(){
 // Divisor recursion for ordinary mu.
 prefix[1]=1;
 for(int d=1;d<=N;++d)if(prefix[d])
  for(int m=d+d;m<=N;m+=d)prefix[m]-=prefix[d];
 for(int d=1;d<=N;d++)prefix[d]+=prefix[d-1];
 constexpr Z x=70750000000LL;
 constexpr int d[16]={1,5,7,35,11,55,77,385,13,65,91,455,143,715,1001,5005};
 constexpr int ref[16]={-6274,-5912,19345,-7885,8393,-4476,-5252,3877,1213,-10022,-1647,2926,-5874,3248,3772,-1739};
 Z sum=0;
 for(int i=0;i<16;i++){
  Z r=(__builtin_parity(i)?-1:1)*sift(x/d[i],6);
  printf("d=%d r=%lld\n",d[i],r);
  assert(r==ref[i]);sum+=r;
 }
 assert(sum==sift(x,2)&&sum==-6307);
 printf("PASS X=%lld V=%lld face=%d surplus=%d\n",x,sum,ref[0]+ref[1]+ref[2]+ref[3],ref[2]+ref[0]+ref[3]);
}
