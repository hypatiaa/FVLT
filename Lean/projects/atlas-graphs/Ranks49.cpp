#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
int main(){
 const int64_t top=8000000000LL,B=1<<20;
 vector<int64_t> primes;
 for(int64_t p=3;p*p<=top;p+=2){
  bool ok=true;for(auto d:primes){if(d*d>p)break;if(p%d==0){ok=false;break;}}
  if(ok)primes.push_back(p);
 }
 int64_t count[2]={},last[2]={},j=0,low=top;
 vector<uint8_t>s(B);
 for(int64_t a=1;a<=top;a+=2*B){
  fill(s.begin(),s.end(),1);
  for(auto p:primes){
   if(p*p>=a+2*B)break;
   auto i=max(p*p,((a+p-1)/p)*p);
   if(i%2==0)i+=p;
   for(;i<a+2*B;i+=2*p)s[(i-a)/2]=0;
  }
  for(int t=0;t<B;t++){
   int64_t x=a+2*t;if(x>top)break;
   if(!s[t]||x<17||x==19)continue;
   int z=(x%5==1||x%5==4);++j;last[z]=j;++count[z];
   if(j>2*(1+last[1-z])){cerr<<"bad rank "<<j<<" "<<x<<endl;return 1;}
   if(j>=100){
    auto margin=3*min(count[0],count[1])-j;
    low=min(low,margin);
    if(margin<0){cerr<<"bad margin "<<x<<endl;return 2;}
   }
  }
 }
 cout<<"limit "<<top<<" eligible "<<j<<" negative "<<count[0]<<" positive "<<count[1]<<" min_margin_from_rank_100 "<<low<<" PASS"<<endl;
}
