#include <primesieve.hpp>
#include <iostream>
#include <cstdint>
int main() {
 primesieve::iterator it;
 std::int64_t n=0,plus=0,run=0,prev=0;
 for (;;) {
  auto p=it.next_prime();
  if (p>8000000000ULL) break;
  if (p<17 || p==19) continue;
  auto z=((p%5)*(p%5)%5==1)?1:-1;
  ++n;
  plus+=z==1;
  run=(z==prev)?run+1:1;
  prev=z;
  if (2*run>n+2 || (n>=100 && (3*plus<n || 3*plus>2*n))) {
   std::cerr<<"failure "<<p<<std::endl;return 1;
  }
 }
 std::cout<<primesieve::primesieve_version()<<" "<<n<<" "<<plus<<" "<<n-plus<<" PASS\n";
}
