#define main transport_sweep_main
#include "rank_transport_policy3_base.cpp"
#undef main

int main() {
    constexpr int peak=73791943, first=peak-500000, last=peak+500000, block=100000;
    constexpr u64 num=1151*1151, den=1000*1000;
    const Data data(first,last);
    std::vector<int> positive(last-first+2);
    for (const auto& group:data.plus) for (const auto& s:group) {
        const int l=std::max(first,s.r), h=std::min(last+1,2*s.q);
        if (l<h) { ++positive[l-first]; --positive[h-first]; }
    }
    std::partial_sum(positive.begin(),positive.end(),positive.begin());
    std::unique_ptr<Match> prev;
    int known=0, max_at=first, max_cap=-1, max_minus_at=first, max_minus=-1;
    for (int l=first;l<=last;l+=block) {
        const int h=std::min(last,l+block-1);
        auto m=std::make_unique<Match>(data,l,h,Radius(wide(l)*num,den));
        if (prev) m->seed(*prev);
        prev.reset();
        m->solve();
        const auto cert=m->verify(l,h,num,den);
        const int start_known=known;
        for (int x=l;x<=h;++x) {
            const int p=positive[x-first],n=data.totals[x-first]-p;
            const int lower=cert.matching[x-l], cap=std::max(p,n)-lower;
            assert(lower<=std::min(p,n));
            known+=wide(cap)*cap<=x;
            if (max_cap<0 || wide(cap)*cap*max_at>wide(max_cap)*max_cap*x) {
                max_at=x;max_cap=cap;
            }
            if (max_minus<0 || wide(n-lower)*(n-lower)*max_minus_at>
                               wide(max_minus)*max_minus*x) {
                max_minus_at=x;max_minus=n-lower;
            }
        }
        std::cout<<"block "<<l<<' '<<h<<' '<<known-start_known<<std::endl;
        if (l<=peak && peak<=h) {
            Match point(data,peak,peak,Radius(wide(peak)*num,den));
            point.seed(*m);
            point.solve();
            const auto exact=point.verify(peak,peak,num,den);
            assert(exact.matching[0]==point.count && exact.cover[0]==point.count);
            std::cout<<"peak "<<peak<<' '<<int(point.p.v.size())-point.count<<' '
                     <<int(point.n.v.size())-point.count<<' '<<point.count<<std::endl;
        }
        prev=std::move(m);
    }
    std::cout<<"summary "<<known<<' '<<last-first+1<<' '<<max_at<<' '<<max_cap<<' '
             <<max_minus_at<<' '<<max_minus<<std::endl;
}
