// Independent of the Python segmented sieve. Re-factor all listed q, 
// replay the events from no edges, verify the final partial involution.
#include <numeric>
#include <map>
#include <vector>
#include <fstream>
#include <iostream>
#include <cassert>
#include <string>
#include <set>
using namespace std;
using Z=long long;
constexpr Z X=70750000000LL;
vector<Z> primes;
int mu(Z q){
 int s=1;
 for(Z p:primes){
  if(p*p>q)break;
  if(q%p==0){
   q/=p;
   if(q%p==0)return 0;
   s=-s;
  }
 }
 return q==1?s:-s;
}
struct Unit{Z row,sign,goal,link;};
int main(){
 vector<bool> seen(270000);
 for(Z p=2;p<270000;p++)if(!seen[p]){
  primes.push_back(p);
  for(Z j=p*p;j<270000;j+=p)seen[j]=true;
 }
 ifstream terms("terms.tsv"),events("events.tsv"),src("scale.out");
 assert(terms&&events&&src);
 map<Z,Unit> all;
 map<Z,int> balance;
 Z q,d,w,n;
 while(terms>>q>>d>>w>>n){
  assert(!all.count(q)&&q>X/2&&q<=X&&gcd(q,6)==1);
  assert(d==gcd(q,5005)&&mu(q)==w&&abs(w)==1);
  all[q]={d,w,n,0};
  balance[d]+=w;
 }
 assert(terms.eof());
 // The pinned restricted summatory recursion independently supplies all row nets.
 string tag;
 Z x;
 assert(src>>tag>>x&&tag=="X"&&x==X);
 assert(src>>tag&&tag=="rows");
 for(int v=0;v<16;v++){
  int u;assert(src>>u);
  int dv=1,j=1;
  for(int p:{5,7,11,13}){if(v&j)dv*=p;j*=2;}
  assert(balance.at(dv)==u);
 }
 cout<<"PASS "<<all.size()<<" factorizations, band, wheel, 16 independent row sums\n";
 int updates=0,broken=0,live=0;
 Z a,b; set<Z> usedt;
 vector<Z> quartet;
 while(events>>tag>>a>>b){
  auto &u=all.at(a),&v=all.at(b);
  assert(u.sign+v.sign==0&&a/u.row!=b/v.row);
  Z lo=min(u.row,v.row),hi=max(u.row,v.row);
  assert(lo==hi||hi==5*lo||hi==7*lo||hi==11*lo||hi==13*lo);
  if(tag=="open"){
   assert(u.link==b&&v.link==a&&lo==hi);
   u.link=v.link=0;live--;broken++;
   quartet={a,b};
  }else{
   assert(!u.link&&!v.link);
   u.link=b;v.link=a;live++;
   if(tag=="via1"){
    if(quartet.size()==2){
     assert(b==quartet[1]);quartet.push_back(a);
    }else{
     assert(quartet.size()==3&&a==quartet[0]);
     Z t=a/1591;
     assert(t>=31300000&&t<=31700000&&mu(t)==1&&usedt.insert(t).second);
     assert(1591*t==a&&1601*t==quartet[1]&&1561*t==quartet[2]&&1615*t==b);
     quartet.clear();
    }
   }
  }
  updates++;
 }
 assert(events.eof()&&usedt.size()==5186);
 int net=0,survivors=0;
 for(auto &[i,u]:all){
  assert(u.goal==u.link);
  if(u.link)assert(all.at(u.link).link==i);
  else {assert(u.row==65&&u.sign==-1);survivors++;}
  net+=u.sign;
 }
 assert(net==-6307&&survivors==-net&&2*live+survivors==int(all.size()));
 cout<<"PASS "<<updates<<" events, "<<broken<<" old pairs removed, "<<usedt.size()
     <<" diagonal exchanges, "<<live<<" disjoint final pairs, "<<survivors<<" negative units on 65\n";
}
