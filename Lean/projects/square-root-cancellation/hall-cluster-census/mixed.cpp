#define main transport_sweep_main
#include "rank_transport_policy3_base.cpp"
#undef main

int main() {
    constexpr int x = 50000000;
    constexpr u64 den = 1000000, small = 1151*1151, large = 1250*1250;
    const Data data(x,x);
    const Radius old_radius(wide(x)*small, den), new_radius(wide(x)*large, den);
    Match narrow(data, x, x, old_radius);
    narrow.solve();
    for (bool widen_low : {true, false}) {
        Match m(data, x, x, new_radius);
        const auto is_wide = [&](int rank) { return (rank < 4) == widen_low; };
        for (int rank = 1; rank < ranks; ++rank)
            if (!is_wide(rank)) m.routes[rank] = narrow.routes[rank];
        m.seed(narrow);
        m.solve();
        for (int i = 0; i < int(m.pm.size()); ++i) {
            if (m.pm[i] < 0) continue;
            const auto& radius = is_wide(m.p.rank[i]) ? new_radius : old_radius;
            assert(radius.contains(*m.p.v[i], *m.n.v[m.pm[i]]));
        }
        const auto verified = m.verify(x, x, large, den);
        assert(verified.matching[0] == m.count && verified.cover[0] == m.count);
        const int p = int(m.p.v.size()), n = int(m.n.v.size());
        std::cout << "mixed " << (widen_low ? "low" : "high") << ' ' << m.count << ' '
                  << p-m.count << ' ' << n-m.count << ' ' << data.weight(x,m.count) << std::endl;
    }
}
