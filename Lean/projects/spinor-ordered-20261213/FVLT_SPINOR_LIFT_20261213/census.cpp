// Exact clipped spinor masks. μ is sieved directly and checked on the original band.
#include <iostream>
#include <vector>
#include <array>
#include <map>
#include <numeric>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using Z=long long;
constexpr int d[]={1,5,7,35,11,55,77,385,13,65,91,455,143,715,1001,5005};
struct Cell {Z count[3]={}; Z signed_core=0;};
int main(){
  static const int N=73791943;
  vector<int8_t> mu(N+1,1); vector<bool> seen(N+1);
  for(int p=2;p<=N;++p) if(!seen[p]){
    for(int k=p;k<=N;k+=p){seen[k]=true;mu[k]=-mu[k];}
    for(Z k=Z(p)*p;k<=N;k+=Z(p)*p)mu[k]=0;
  }
  cout<<"X\tmask\tnegative_mu\ttensor_zero\tpositive_mu\tcoefficient\tcharge\n";
  auto audit=[&](int X,bool detail){
    map<int,Cell> cells;
    Z direct=0, fullAbs=0;
    for(int n=X/2+1;n<=X;n++)if(n%2&&n%3){
       direct+=mu[n]; fullAbs+=abs(mu[n]);
    }
    for(int m=1;m<=X;++m){
       if(m%2==0||m%3==0||m%5==0||m%7==0||m%11==0||m%13==0)continue;
       int mask=0, s=0;
       for(int j=0;j<16;++j){
         Z n=Z(m)*d[j];
         if(X/2<n&&n<=X){mask|=1<<j;s+=mu[n];}
       }
       if(!mask)continue;
       Cell& c=cells[mask]; ++c.count[1+int(mu[m])]; c.signed_core+=s;
    }
    Z aggregate=0, budget=0, before=0, root=0;
    for(auto &[mask,c]:cells){
        int coeff=0;
        for(int j=0;j<16;++j)if((mask>>j)&1)coeff+=mu[d[j]];
        assert(abs(coeff)==__builtin_popcount(unsigned(mask)));
        assert(c.signed_core==coeff*(c.count[2]-c.count[0]));
        if(detail)cout<<X<<'\t'<<mask<<'\t'<<c.count[0]<<'\t'<<c.count[1]<<'\t'<<c.count[2]<<'\t'<<coeff<<'\t'<<c.signed_core<<'\n';
        before+=abs(coeff)*(c.count[2]+c.count[0]);
        aggregate+=c.signed_core; budget+=abs(c.signed_core);
        if(mask==1)root=c.signed_core;
    }
    assert(aggregate==direct&&before==fullAbs);
    if(detail)cerr<<X<<'\t'<<cells.size()<<'\t'<<before<<'\t'<<budget<<'\t'<<root<<'\t'<<direct<<'\n';
    return budget;
  };
  cerr<<"X\tmasks\tbefore_abs\tafter_abs\troot\tV\n";
  int first=0;
  for(int X=1;X<=5000;++X){Z c=audit(X,false);if(!first&&c*c>X)first=X;}
  cerr<<"# First unit budget failure within 5000: "<<first<<"\n";
  if(first)audit(first,true);
  for(int X:{1000,10000,100000,720720,1000000,5001000,10000000,49999903,73791943})audit(X,true);
}
