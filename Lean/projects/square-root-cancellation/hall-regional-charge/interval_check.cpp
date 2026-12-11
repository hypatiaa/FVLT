#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

struct Check {
    int cutoff, region, signed_count;
    std::string side;
    uint64_t first, last;
};

int main() {
    std::vector<Check> checks;
    int limit=0;
    for (Check c; std::cin>>c.cutoff>>c.side>>c.region>>c.first>>c.last>>c.signed_count;) {
        checks.push_back(c);
        limit=std::max(limit,c.cutoff);
    }
    assert(!checks.empty() && std::cin.eof());

    // Independently sieve the *coefficients*, with no use of the Hall matching.
    std::vector<int8_t> mu(limit+1,1);
    std::vector<bool> composite(limit+1);
    for (int p=3;p<=limit;p+=2) {
        if (composite[p]) continue;
        const int64_t square=int64_t(p)*p;
        for (int64_t j=square;j<=limit;j+=2*p) composite[j]=true;
        if (p==3) continue;
        for (int j=p;j<=limit;j+=2*p) mu[j]=-mu[j];
        for (int64_t j=square;j<=limit;j+=2*square) mu[j]=0;
    }
    std::vector<int> support;
    for (int q=1;q<=limit;q+=2) if (q%3 && mu[q]) support.push_back(q);

    for (auto const& c:checks) {
        auto start=std::upper_bound(support.begin(),support.end(),c.cutoff/2)-support.begin();
        auto stop=std::upper_bound(support.begin(),support.end(),c.cutoff)-support.begin();
        start+=start%2; stop-=stop%2;
        const auto product=[&](size_t pair) {
            return uint64_t(support[2*pair])*support[2*pair+1];
        };
        const auto find=[&](uint64_t target) {
            size_t lo=start/2, hi=stop/2;
            while (lo<hi) {
                const size_t mid=lo+(hi-lo)/2;
                if (product(mid)<target) lo=mid+1;
                else hi=mid;
            }
            assert(lo<size_t(stop/2) && product(lo)==target);
            return 2*lo;
        };
        const size_t left=find(c.first), right=find(c.last)+1;
        assert(left<=right && (c.side=="reverse" || c.side=="forward"));
        int sum=0;
        for (size_t j=left;j<=right;++j) sum+=mu[support[j]];
        assert(sum==(c.side=="forward"?2:-2)*c.signed_count);
        std::cout<<"interval "<<c.cutoff<<' '<<c.side<<' '<<c.region<<' '
                 <<support[left]<<' '<<support[right]<<' '<<sum<<'\n';
    }
    std::cout<<"checked "<<checks.size()<<'\n';
}
