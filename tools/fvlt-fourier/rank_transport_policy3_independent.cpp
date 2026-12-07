#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>

// Replay a Hall subset from its actual positive-shell intervals. This path
// neither builds the transport graph nor computes a matching. It uses a
// segmented arithmetic sieve initialized with the exact global support parity.
using u64=uint64_t;
using u128=__uint128_t;
constexpr int max_rank=16;

struct Span {
    int q0,r0,q1,r1,count,seen=0;
    u64 first,last,previous=0;
};

u64 integer_root(u64 n) {
    u64 r=std::sqrt(double(n));
    while(u128(r)*r>n) --r;
    while(u128(r+1)*(r+1)<=n) ++r;
    return r;
}

std::array<u64,4> multiply(u128 a,u128 b) {
    const u128 low=u128(u64(a))*u64(b),cross1=(a>>64)*u64(b),cross2=u128(u64(a))*(b>>64),high=(a>>64)*(b>>64);
    const u128 carry1=(low>>64)+u64(cross1)+u64(cross2);
    const u128 carry2=(carry1>>64)+(cross1>>64)+(cross2>>64)+u64(high);
    return {u64((carry2>>64)+(high>>64)),u64(carry2),u64(carry1),u64(low)};
}

bool near(u64 a,u64 b,u64 radius_num,u64 radius_den) {
    if(a>b) std::swap(a,b);
    const u128 delta=u128(b-a)*radius_den;
    if(delta<=radius_num) return true;
    const u128 e=delta-radius_num;
    return multiply(e,e)<=multiply(u128(4)*a*radius_den,radius_num);
}

bool allowed(int p,int n,bool policy3) {
    return p==n || (p==4 && (n==2 || n==6)) || (p==8 && (n==6 || (policy3 && n==10))) || (policy3 && p==10 && n==8);
}

int coprime_six_count(int x) { return 2*(x/6)+(x%6>=1)+(x%6>=5); }

int main(int argc,char** argv) {
    if(argc!=2 && argc!=3) { std::cerr<<"usage: hall-recheck SCOUT_PROFILE.tsv [policy3]\n";return 2; }
    const bool policy3=argc==3 && std::string(argv[2])=="policy3";
    std::ifstream input(argv[1]);
    assert(input);
    int x=0,expected_p=0,expected_n=0,expected_b=0,expected_m=0,expected_weight=0,budget=0,expected_delta=0,allowance=0;
    int expected_signed=0,expected_signed_b=0;
    std::array<std::vector<Span>,max_rank> spans;
    std::array<int,max_rank> expected_a{},expected_b_neighbors{},count_p{},count_n{};
    std::string line;
    while(std::getline(input,line)) {
        std::istringstream row(line);
        std::string name;
        row>>name;
        if(name=="point") row>>x>>expected_p>>expected_n>>expected_b>>expected_m>>expected_weight>>budget>>expected_delta>>allowance;
        if(name=="rank") {
            int at,rank,n,p;row>>at>>rank>>p>>n;assert(at==x && rank<max_rank);
            row>>expected_a[rank]>>expected_b_neighbors[rank];
        }
        if(name=="component") {
            int at,rank;Span s{};
            row>>at>>rank>>s.q0>>s.r0>>s.q1>>s.r1>>s.count;
            assert(at==x && rank<max_rank && s.q0<=s.q1 && s.count>0);
            s.first=u64(s.q0)*s.r0;s.last=u64(s.q1)*s.r1;
            auto& list=spans[rank];
            assert(list.empty() || list.back().last<s.first);
            list.push_back(s);
        }
        if(name=="signed") {int at;row>>at>>expected_signed>>expected_signed_b; assert(at==x);}
    }
    assert(x && budget==int(integer_root(x)));

    const int limit=integer_root(x);
    std::vector<int> primes;
    std::vector<bool> composite(limit+1);
    std::vector<int8_t> mu_small(limit+1,1);
    for(int p=2;p<=limit;++p) {
        if(composite[p]) continue;
        primes.push_back(p);
        for(int j=p;j<=limit;j+=p) {mu_small[j]=-mu_small[j];if(j>p)composite[j]=true;}
        for(int j=p*p;j<=limit;j+=p*p) mu_small[j]=0;
    }
    const int half=x/2;
    int support_before=0;
    for(int d=1;d<=half/d;++d) if(d%2 && d%3)
        support_before+=mu_small[d]*coprime_six_count(half/(d*d));

    const u64 rn=u64(x)*1151*1151,rd=1000*1000;
    std::array<size_t,max_rank> position{};
    std::array<std::array<size_t,max_rank>,max_rank> negpos{};
    std::array<int,max_rank> a{},b{};
    int old_other_count=0,rank4_marginal_count=0,fresh8_count=0,overlap_count=0;
    int pending=0,pending_sign=0,pending_rank=0,boundary=0,signed_total=0;
    int queue_sign=0,geometry_matches=0;
    std::deque<u64> queue;
    bool skip_first=support_before%2;
    auto rank_of = [&](int n) {
        int r=0;
        for(int prime:primes) {
            if(prime>n/prime) break;
            if(n%prime==0) {++r;do n/=prime;while(n%prime==0);}
        }
        return r+(n>1);
    };
    auto consume = [&](int q,int rank) {
        const int sign=(rank%2)?-1:1;
        signed_total+=sign;
        if(skip_first) {boundary+=sign;skip_first=false;return;}
        if(!pending) {pending=q;pending_sign=sign;pending_rank=rank;return;}
        int p=pending;pending=0;
        if(pending_sign!=sign) return;
        const int k=pending_rank+rank-2*rank_of(std::gcd(p,q));
        assert(k<max_rank && k>0 && k%2==0);
        const u64 product=u64(p)*q;
        // With unrestricted rank links, pairing the first compatible opposites
        // is optimal on a line: an exchange can uncross any two competing edges.
        if(sign!=queue_sign) {
            while(!queue.empty() && !near(queue.front(),product,rn,rd)) queue.pop_front();
            if(!queue.empty()) {queue.pop_front();++geometry_matches;}
            else {queue_sign=sign;queue.push_back(product);}
        } else queue.push_back(product);
        if(sign>0) {
            ++count_p[k];
            auto& at=position[k];auto& list=spans[k];
            while(at<list.size() && list[at].last<product) ++at;
            if(at==list.size() || list[at].first>product) return;
            auto& s=list[at];
            if(s.seen==0) assert(p==s.q0 && q==s.r0);
            else assert(near(s.previous,product,4*rn,rd));
            ++s.seen;++a[k];s.previous=product;
            assert(s.seen<=s.count);
            if(s.seen==s.count) assert(p==s.q1 && q==s.r1);
        } else {
            ++count_n[k];
            bool from4=false,old_other=false,new_edge=false;
            for(int posrank=2;posrank<max_rank;posrank+=2) {
                if(!allowed(posrank,k,true)) continue;
                auto& at=negpos[posrank][k];auto const& list=spans[posrank];
                while(at<list.size() && product>list[at].last && !near(product,list[at].last,rn,rd)) ++at;
                if(at<list.size() && (product>=list[at].first || near(product,list[at].first,rn,rd))) {
                    if(posrank==4) from4=true;
                    else if(posrank==10 && k==8) new_edge=true;
                    else old_other=true;
                }
            }
            if(from4 || old_other || (policy3 && new_edge)) ++b[k];
            if(old_other) ++old_other_count;
            if(from4 && !old_other) ++rank4_marginal_count;
            if(from4 && old_other) ++overlap_count;
            if(new_edge && !old_other) {
                assert(k==8 && !from4);
                ++fresh8_count;
            }
        }
    };

    constexpr int block=1<<20;
    std::vector<int> remaining(block);
    std::vector<uint8_t> count(block);
    for(int lo=half+1;lo<=x;lo+=block) {
        int hi=std::min(x,lo+block-1),length=hi-lo+1;
        std::iota(remaining.begin(),remaining.begin()+length,lo);
        std::fill(count.begin(),count.begin()+length,0);
        for(int prime:primes) {
            if(prime>hi/prime) break;
            if(prime<5) continue;
            for(int n=lo+(prime-lo%prime)%prime;n<=hi;n+=prime) {
                int i=n-lo;
                if(count[i]&128) continue;
                remaining[i]/=prime;
                if(remaining[i]%prime==0) count[i]|=128;
                else ++count[i];
            }
        }
        for(int n=lo|1;n<=hi;n+=2) {
            const int i=n-lo;
            if(n%3==0 || count[i]&128) continue;
            consume(n,count[i]+(remaining[i]>1));
        }
    }
    if(pending) boundary+=pending_sign;
    assert(signed_total==expected_signed && boundary==expected_signed_b && std::abs(boundary)==expected_b);
    assert(std::accumulate(count_p.begin(),count_p.end(),0)==expected_p);
    assert(std::accumulate(count_n.begin(),count_n.end(),0)==expected_n);
    int delta=0;
    for(int k=2;k<max_rank;k+=2) {
        for(auto const& s:spans[k]) assert(s.count==s.seen);
        assert(a[k]==expected_a[k] && b[k]==expected_b_neighbors[k]);
        delta+=a[k]-b[k];
        if(a[k] || b[k]) std::cout<<"rank "<<k<<' '<<a[k]<<' '<<b[k]<<' '<<a[k]-b[k]<<'\n';
    }
    assert(delta==expected_delta && delta==expected_p-expected_m);
    assert(2*(expected_n-expected_p)+4*delta+expected_b==expected_weight);
    const int other_selected=std::accumulate(a.begin(),a.end(),0)-a[4];
    const int other_deficit=other_selected-old_other_count;
    const int rank4_marginal=a[4]-rank4_marginal_count;
    assert(other_deficit+rank4_marginal-(policy3 ? fresh8_count : 0)==delta);
    std::cout<<"competition "<<x<<" other_deficit "<<other_deficit
             <<" rank4_marginal "<<rank4_marginal<<" overlap "<<overlap_count
             <<" fresh8 "<<fresh8_count<<'\n';
    const int geometry_weight=2*(expected_p+expected_n-2*geometry_matches)+expected_b;
    assert(geometry_weight<=expected_weight);
    std::cout<<"replay "<<x<<" delta "<<delta<<" allowance "<<allowance<<" weight "<<expected_weight
             <<" budget "<<budget<<" signed_band "<<signed_total<<" support_before "<<support_before
             <<" all_rank_weight "<<geometry_weight<<" PASS\n";
}
