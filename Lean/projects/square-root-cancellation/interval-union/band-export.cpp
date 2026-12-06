#include <cstdlib>
#include <iterator>
#include <limits>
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
    const bool alternate=std::getenv("HALL_TWO_ANCHORS")!=nullptr;
    if(alternate) {
        for(auto& v:spans) v.clear();
        auto add=[&](int q,int r){
            const u64 c=u64(q)*r;
            spans[4].push_back(Span{q,r,q,r,1,0,c,c,0});
        };
        expected_a.fill(0); expected_b_neighbors.fill(0);
        expected_a[4]=2;
        if(x==259573633) {
            add(236318177,236318179); add(236381609,236381611);
            expected_b_neighbors[2]=313;expected_b_neighbors[4]=1226;expected_b_neighbors[6]=1183;
        } else {
            assert(x==500000000);
            add(470713723,470713727); add(470817583,470817587);
            expected_b_neighbors[2]=386;expected_b_neighbors[4]=1743;expected_b_neighbors[6]=1647;
        }
        expected_delta=2-std::accumulate(expected_b_neighbors.begin(),expected_b_neighbors.end(),0);
        expected_m=expected_p-expected_delta;
        expected_weight=2*(expected_n-expected_p)+4*expected_delta+expected_b;
    }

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
    struct Counts { int p=0,n=0,selected=0,covered=0,n_own=0,from4=0; };
    const auto& anchor=spans[4];
    std::vector<std::array<Counts,max_rank>> tiles(2*anchor.size()+1);
    size_t anchor_at=0,direct_at=0;
    struct Clip { u64 lo,hi; size_t tile,span; };
    struct Negative { u64 center; unsigned source_mask; bool inside; };
    std::array<std::vector<Clip>,max_rank> interior_clips;
    std::array<std::vector<u64>,max_rank> exterior_p, free_n;
    std::array<std::vector<Negative>,max_rank> all_n;
    int selected_inside=0,selected_outer8=0;
    std::vector<int> denominator_sum(anchor.size());
    std::array<size_t,max_rank> own_at{};
    constexpr int mask_count=1<<(max_rank/2);
    std::array<std::array<int,mask_count>,max_rank> attribution{};
    int old_other_count=0,rank4_marginal_count=0,fresh8_count=0,overlap_count=0;
    int pending=0,pending_sign=0,pending_rank=0,boundary=0,signed_total=0;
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
        const u64 squared=u64(q)*q;
        while(direct_at<anchor.size() && squared>anchor[direct_at].last) ++direct_at;
        if(direct_at<anchor.size() && squared>=anchor[direct_at].first) denominator_sum[direct_at]+=sign;
        if(skip_first) {boundary+=sign;skip_first=false;return;}
        if(!pending) {pending=q;pending_sign=sign;pending_rank=rank;return;}
        int p=pending;pending=0;
        if(pending_sign!=sign) return;
        const int k=pending_rank+rank-2*rank_of(std::gcd(p,q));
        assert(k<max_rank && k>0 && k%2==0);
        const u64 product=u64(p)*q;
        while(anchor_at<anchor.size() && product>anchor[anchor_at].last) ++anchor_at;
        const size_t tile=2*anchor_at+(anchor_at<anchor.size() && product>=anchor[anchor_at].first);
        auto& measure=tiles[tile][k];
        auto& own=own_at[k];
        while(own<spans[k].size() && product>spans[k][own].last) ++own;
        const bool in_own=own<spans[k].size() && product>=spans[k][own].first;
        if(sign>0) {
            ++count_p[k];
            ++measure.p;
            auto& at=position[k];auto& list=spans[k];
            while(at<list.size() && list[at].last<product) ++at;
            const bool selected=at<list.size() && product>=list[at].first;
            if(tile%2==0 && k!=4) exterior_p[k].push_back(product);
            if(tile%2==0 && k==8 && selected) ++selected_outer8;
            if(tile%2==1 && selected) {
                ++selected_inside;
                auto& clips=interior_clips[k];
                if(clips.empty() || clips.back().tile!=tile || clips.back().span!=at)
                    clips.push_back({product,product,tile,at});
                else {
                    assert(near(clips.back().hi,product,4*rn,rd));
                    clips.back().hi=product;
                }
            }
            assert(in_own==selected);
            if(!selected) return;
            ++measure.selected;
            auto& s=list[at];
            if(s.seen==0) assert(p==s.q0 && q==s.r0);
            else assert(near(s.previous,product,4*rn,rd));
            ++s.seen;++a[k];s.previous=product;
            assert(s.seen<=s.count);
            if(s.seen==s.count) assert(p==s.q1 && q==s.r1);
        } else {
            ++count_n[k];
            ++measure.n;
            if(in_own) ++measure.n_own;
            bool from4=false,old_other=false,new_edge=false;
            unsigned source_mask=0;
            for(int posrank=2;posrank<max_rank;posrank+=2) {
                if(!allowed(posrank,k,true)) continue;
                auto& at=negpos[posrank][k];auto const& list=spans[posrank];
                while(at<list.size() && product>list[at].last && !near(product,list[at].last,rn,rd)) ++at;
                if(at<list.size() && (product>=list[at].first || near(product,list[at].first,rn,rd))) {
                    if(policy3 || !(posrank==10 && k==8)) source_mask|=1u<<(posrank/2);
                    if(posrank==4) from4=true;
                    else if(posrank==10 && k==8) new_edge=true;
                    else old_other=true;
                }
            }
            const bool covered=from4 || old_other || (policy3 && new_edge);
            if(from4) ++measure.from4;
            assert(!in_own || covered);
            assert((source_mask!=0)==covered);
            if(tile%2==0 && covered) ++attribution[k][source_mask];
            all_n[k].push_back({product,source_mask,tile%2==1});
            if(covered) {++b[k];++measure.covered;}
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
    int tile_delta=0,tile_signed=0;
    int s_core=0,missing_n=0,missing_p=0,extra_p=0,extra_n=0,halo=0;
    for(size_t j=0;j<tiles.size();++j) {
        Counts total;
        for(int k=2;k<max_rank;k+=2) {
            const auto c=tiles[j][k];
            total.p+=c.p;total.n+=c.n;total.selected+=c.selected;total.covered+=c.covered;total.n_own+=c.n_own;total.from4+=c.from4;
            std::cout<<"tile_rank "<<j<<' '<<k<<' '<<c.p<<' '<<c.n<<' '<<c.selected<<' '<<c.covered<<' '<<c.n_own<<' '<<c.from4<<'\n';
        }
        if(j%2==1) {
            s_core+=total.p-total.n;
            const int direct=denominator_sum[j/2];
            assert(2*(total.p-total.n)==direct+2);
            std::cout<<"mobius_core "<<j<<' '<<direct<<' '<<total.p-total.n<<'\n';
            missing_n+=total.n-total.covered;
            missing_p+=total.p-total.selected;
        } else {
            extra_p+=total.selected;
            extra_n+=total.covered;
            halo+=total.from4;
        }
        tile_delta+=total.selected-total.covered;
        tile_signed+=total.p-total.n;
        std::cout<<"tile "<<j<<' '<<total.p<<' '<<total.n<<' '<<total.selected<<' '<<total.covered<<' '<<total.n_own<<'\n';
    }
    assert(tile_delta==delta && 2*tile_signed+boundary==signed_total);
    assert(s_core+missing_n-missing_p+extra_p-extra_n==delta && halo<=extra_n);
    std::cout<<"mask "<<x<<' '<<s_core<<' '<<missing_n<<' '<<missing_p<<' '<<extra_p
             <<' '<<extra_n<<' '<<halo<<' '<<s_core+missing_n+extra_p-halo<<' '<<delta<<' '<<allowance<<'\n';
    int union_count=0,rank4_count=0,other_same=0,cross_only=0,incidences=0;
    for(int k=2;k<max_rank;k+=2) for(int mask=1;mask<mask_count;++mask) {
        const int count=attribution[k][mask];
        if(!count) continue;
        union_count+=count;
        int pop=0;
        for(int rank=2;rank<max_rank;rank+=2) pop+=(mask>>(rank/2))&1;
        incidences+=pop*count;
        if(mask&(1<<(4/2))) rank4_count+=count;
        else if(mask&(1<<(k/2))) other_same+=count;
        else cross_only+=count;
        std::cout<<"outer_mask "<<x<<' '<<k<<' '<<mask<<' '<<count<<'\n';
    }
    assert(union_count==extra_n && rank4_count==halo && rank4_count+other_same+cross_only==extra_n);
    std::cout<<"outer_union "<<x<<' '<<union_count<<' '<<rank4_count<<' '<<other_same
             <<' '<<cross_only<<' '<<incidences<<' '<<s_core+missing_n-missing_p+extra_p-rank4_count-other_same
             <<' '<<allowance<<'\n';
    int base_covered=0,new_inside8=0,new_outside8=0,new_same8=0;
    std::array<int,max_rank> added_by8{};
    assert(policy3 && fresh8_count==0);
    for(int k=2;k<max_rank;k+=2) {
        std::array<size_t,max_rank> cursor{};
        size_t out8=0;
        for(auto const& neg:all_n[k]) {
            bool base=false;
            for(int p=2;p<max_rank;p+=2) {
                if(!allowed(p,k,true) || (p==10 && k==8)) continue;
                const auto& list=interior_clips[p];
                auto& j=cursor[p];
                while(j<list.size() && neg.center>list[j].hi && !near(neg.center,list[j].hi,rn,rd)) ++j;
                if(j<list.size() && (neg.center>=list[j].lo || near(neg.center,list[j].lo,rn,rd))) base=true;
            }
            if(base) {
                assert(neg.source_mask);
                ++base_covered;
            } else if(!neg.inside) free_n[k].push_back(neg.center);
            if(k!=6 && k!=8 && k!=10) continue;
            const auto& pos8=exterior_p[8];
            while(out8<pos8.size() && pos8[out8]<neg.center && !near(pos8[out8],neg.center,rn,rd)) ++out8;
            if(out8==pos8.size() || !near(pos8[out8],neg.center,rn,rd)) continue;
            if(!neg.source_mask) {
                ++added_by8[k];
                if(neg.inside) ++new_inside8;
                else ++new_outside8;
            }
            if(k==8 && !neg.inside && !(neg.source_mask&(1<<(8/2)))) ++new_same8;
        }
    }

    assert(fresh8_count==0);
    const int base_delta=selected_inside-base_covered;
    const auto& local_supply=free_n[6];
    std::vector<uint8_t> paid8(exterior_p[8].size());
    size_t n8=0;
    for(size_t i=0;i<exterior_p[8].size();++i) {
        const u64 c=exterior_p[8][i];
        while(n8<free_n[8].size() && free_n[8][n8]<c && !near(free_n[8][n8],c,rn,rd)) ++n8;
        if(n8<free_n[8].size() && near(free_n[8][n8],c,rn,rd)) {paid8[i]=1;++n8;}
    }
    auto deep=[&](u64 c) {
        if(near(c,u64(x/2)*(x/2),rn,rd) || near(c,u64(x)*x,rn,rd)) return false;
        for(auto const& interval:anchor) if(near(c,interval.first,rn,rd) || near(c,interval.last,rn,rd)) return false;
        return true;
    };
    std::vector<u64> deep6,deep8,deep_demand;
    for(u64 c:exterior_p[6]) if(deep(c)) deep6.push_back(c);
    for(size_t i=0;i<exterior_p[8].size();++i)
        if(!paid8[i] && deep(exterior_p[8][i])) deep8.push_back(exterior_p[8][i]);
    std::merge(deep6.begin(),deep6.end(),deep8.begin(),deep8.end(),std::back_inserter(deep_demand));
    std::vector<u64> strip,far;
    for(auto center:deep_demand) {
        bool in_strip=false;
        for(auto const& core:anchor)
            in_strip=in_strip || near(center,core.first,4*rn,rd) || near(center,core.last,4*rn,rd);
        (in_strip ? strip : far).push_back(center);
    }

    assert(!strip.empty() && fresh8_count==0);
    const int m=static_cast<int>(deep_demand.size()), n=static_cast<int>(local_supply.size());
    std::vector<int> low(m),high(m);
    std::vector<uint8_t> is_strip(m);
    int l=0,h=0,strip_position=0;
    for(int j=0;j<m;++j) {
        const u64 c=deep_demand[j];
        while(l<n && local_supply[l]<c && !near(local_supply[l],c,rn,rd)) ++l;
        while(h<n && (local_supply[h]<=c || near(local_supply[h],c,rn,rd))) ++h;
        low[j]=l; high[j]=h;
        if(strip_position<static_cast<int>(strip.size()) && strip[strip_position]==c) {
            is_strip[j]=1;++strip_position;
        }
    }
    assert(strip_position==static_cast<int>(strip.size()));
    if (const char* path = std::getenv("HALL_BAND_STREAM")) {
        std::ofstream stream(path);
        stream << x << ' ' << m << ' ' << n << ' ' << base_delta
               << ' ' << allowance << ' ' << signed_total << '\n';
        for (int i = 0; i < m; ++i)
            stream << deep_demand[i] << ' ' << int(is_strip[i])
                   << ' ' << low[i] << ' ' << high[i] << '\n';
        for (u64 q : local_supply) stream << q << '\n';
        stream.close();
        assert(stream);
    }
    constexpr int impossible=-1000000000;
    struct Choice {int start=-1,previous=0,previous_strip=0;};
    struct Start {int value=impossible; Choice choice{};};
    std::array<std::vector<int>,2> dp{std::vector<int>(m+1),std::vector<int>(m+1,impossible)};
    std::array<std::vector<Choice>,2> from{std::vector<Choice>(m+1),std::vector<Choice>(m+1)};
    Start any,already,contains;
    int past=0;
    auto improve=[&](Start& top,int score,Choice c){if(score>top.value) top={score,c};};
    for(int j=0;j<m;++j) {
        const u64 c=deep_demand[j];
        if(j && !near(deep_demand[j-1],c,4*rn,rd)) any=already=contains=Start{};
        while(past<j && !near(deep_demand[past],c,4*rn,rd)) ++past;
        improve(any,dp[0][past]+low[j]-j,{j,past,0});
        if(dp[1][past]!=impossible)
            improve(already,dp[1][past]+low[j]-j,{j,past,1});
        if(is_strip[j]) contains=any;
        const int right=j+1-high[j];
        auto store=[&](int state,const Start& left){
            dp[state][j+1]=dp[state][j];
            if(left.value!=impossible && right+left.value>dp[state][j+1]) {
                dp[state][j+1]=right+left.value;
                from[state][j+1]=left.choice;
            }
        };
        store(0,any);
        store(1,already.value>=contains.value ? already : contains);
    }
    std::vector<u64> witness_strip;
    for(int demand_strip=0;demand_strip<=1;++demand_strip) {
        std::vector<std::pair<int,int>> intervals;
        int state=demand_strip,k=m;
        while(k>0) {
            const auto step=from[state][k];
            if(step.start<0) {--k;continue;}
            intervals.emplace_back(step.start,k-1);
            assert(step.previous<=step.start && step.previous<k);
            k=step.previous;state=step.previous_strip;
        }
        assert(state==0);
        std::reverse(intervals.begin(),intervals.end());
        int total_p=0,total_n=0,total_strip=0,last=-1;
        for(auto [a,b]:intervals) {
            if(last>=0) assert(!near(deep_demand[last],deep_demand[a],4*rn,rd));
            total_p+=b-a+1;
            total_n+=high[b]-low[a];
            int ss=0;
            for(int i=a;i<=b;++i) {
                if(i>a) assert(near(deep_demand[i-1],deep_demand[i],4*rn,rd));
                if(is_strip[i]) {++ss;if(demand_strip) witness_strip.push_back(deep_demand[i]);}
            }
            total_strip+=ss;
            std::cout<<"witness_interval "<<x<<' '<<demand_strip<<' '<<deep_demand[a]<<' '<<deep_demand[b]
                     <<' '<<b-a+1<<' '<<ss<<' '<<high[b]-low[a]<<' '<<b-a+1-(high[b]-low[a])<<'\n';
            last=b;
        }
        assert(total_p-total_n==dp[demand_strip][m] && (!demand_strip || total_strip>0));
        std::cout<<"interval_maximum "<<x<<' '<<demand_strip<<' '<<intervals.size()
                 <<' '<<total_p<<' '<<total_strip<<' '<<total_n<<' '<<dp[demand_strip][m]
                 <<' '<<base_delta<<' '<<base_delta+dp[demand_strip][m]<<' '<<allowance<<'\n';
    }
    std::vector<int> mask_prefix(n+1);
    size_t sp=0;
    for(int j=0;j<n;++j) {
        const auto c=local_supply[j];
        while(sp<witness_strip.size() && witness_strip[sp]<c && !near(witness_strip[sp],c,rn,rd)) ++sp;
        mask_prefix[j+1]=mask_prefix[j]+(sp<witness_strip.size() && near(witness_strip[sp],c,rn,rd));
    }
    int allocated=0,target=0,forced=0;
    for(int i=0;i<m;++i) if(!is_strip[i]) {
        assert(high[i]>low[i]);
        if(mask_prefix[high[i]]-mask_prefix[low[i]]==high[i]-low[i]) ++forced;
        target=std::max(target,low[i]);
        while(target<high[i] && mask_prefix[target+1]!=mask_prefix[target]) ++target;
        if(target<high[i]) {
            assert(near(deep_demand[i],local_supply[target],rn,rd));
            ++target;++allocated;
        }
    }
    const int collective=static_cast<int>(far.size())-allocated;
    const int pure=static_cast<int>(witness_strip.size())-mask_prefix.back();
    assert(forced<=collective && pure+collective==dp[1][m]);
    std::cout<<"collective_witness "<<x<<' '<<witness_strip.size()<<' '<<mask_prefix.back()
             <<' '<<forced<<' '<<collective<<' '<<pure<<' '<<pure+collective<<'\n';
}
