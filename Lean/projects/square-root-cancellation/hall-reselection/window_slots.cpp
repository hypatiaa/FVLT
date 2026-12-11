#define main transport_sweep_main
#include "rank_transport_policy3_base.cpp"
#undef main

// A matching restricted to the active band gives a lower bound on M(X).
// A cover of the containing graph gives an upper bound, since both its
// band and its radius contain those of the target graph.
void window(int first, int last, int block) {
    constexpr u64 num = 1151*1151, den = 1000*1000;
    constexpr int budget_radius_num = 1151;
    const Data data(first, last);
    std::vector<int> positive(last-first+2);
    for (const auto& group : data.plus)
        for (const auto& shell : group) {
            const int from = std::max(first, shell.r);
            const int until = std::min(last+1, 2*shell.q);
            if (from < until) {
                ++positive[from-first];
                --positive[until-first];
            }
        }
    std::partial_sum(positive.begin(), positive.end(), positive.begin());
    std::cout << "window " << first << ' ' << last << ' ' << budget_radius_num << " 1000\n";
    std::unique_ptr<Match> prev;
    for (int l=first; l<=last; l+=block) {
        const int h=std::min(last, l+block-1);
        auto m = std::make_unique<Match>(data,l,h,Radius(wide(h)*num,den));
        if (prev) m->seed(*prev);
        prev.reset();
        m->solve();
        auto profile=m->verify(l,h,num,den);
        if (l<h && profile.matching!=profile.cover) {
            Match smaller(data,l,h,Radius(wide(l)*num,den));
            smaller.seed(*m);
            smaller.solve();
            const auto extra=smaller.verify(l,h,num,den);
            for (int x=l; x<=h; ++x)
                profile.matching[x-l]=std::max(profile.matching[x-l],extra.matching[x-l]);
        }
        for (int x=l; x<=h; ++x) {
            const int p=positive[x-first], n=data.totals[x-first]-p;
            const int low=profile.matching[x-l], high=std::min({profile.cover[x-l],p,n});
            assert(0<=low && low<=high);
            const int larger=std::max(p,n);
            std::cout << "slot " << x << ' ' << p << ' ' << n << ' ' << low << ' ' << high << ' '
                      << larger-high << ' ' << larger-low << ' ' << data.boundaries[x-first] << '\n';
        }
        std::cout.flush();
        prev=std::move(m);
    }
}

int main() {
    window(4499936, 4500064, 16);
    window(5000936, 5001064, 16);
    window(49999488, 50000512, 32);
}
