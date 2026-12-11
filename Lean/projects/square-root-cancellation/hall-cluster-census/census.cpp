#include "rank_transport_policy3_point.cpp"

// Reuse the exact transport graph and its extremal cut. Every selected
// shell receives one region; target masks check the distinct supply union.
enum Part { Low, High, Six, Other, Edge, Deep, Parts };
constexpr int bit(Part part) { return 1 << part; }
constexpr int interior = bit(Low) | bit(High);
constexpr int collars = bit(Six) | bit(Other);
constexpr int reserve = interior | bit(Other) | bit(Edge) | bit(Deep);

struct Hull {
    const Shell* left;
    const Shell* right;
    std::array<int, Parts> demand{};
    int low_supply = 0, high_fresh = 0, joint_supply = 0;
    int pos_unmatched = 0, neg_unmatched = 0;
    int prefix[2]{}, reserved[2]{}, prefixes[2]{}, failures[2]{};
    int prev_low[2]{-1, -1}, prev_high[2]{-1, -1};
};

struct Zone {
    int hull = -1;
    int side = -1;  // 0 left collar, 1 right collar, -1 inside
};

Zone locate(const std::vector<Hull>& hulls, const Radius& r, const Shell& shell) {
    auto it = std::lower_bound(hulls.begin(), hulls.end(), shell.product,
        [](const Hull& h, u64 p) { return h.right->product < p; });
    if (it != hulls.end() && shell.product >= it->left->product) return {int(it - hulls.begin()), -1};
    if (it != hulls.end() && r.contains(shell, *it->left)) return {int(it - hulls.begin()), 0};
    if (it != hulls.begin() && r.contains(shell, *std::prev(it)->right))
        return {int(std::prev(it) - hulls.begin()), 1};
    return {};
}

void census(const Data& data, const Match& m, int x) {
    const auto& r = m.rho;
    const Radius twice(4 * r.num, r.den), four(16 * r.num, r.den);
    std::vector<Hull> hulls;
    const Shell* prev = nullptr;
    int raw = 0;
    for (int i = m.p.offsets[2]; i < m.p.offsets[3]; ++i) {
        if (m.lp[i] < 0) continue;
        const auto s = m.p.v[i];
        if (!prev || !twice.contains(*prev, *s)) ++raw;
        if (!prev || !four.contains(*prev, *s)) hulls.push_back({s, s});
        else hulls.back().right = s;
        prev = s;
    }
    const auto endpoint = [](int d) { return Shell{d, d, u64(d)*d, u64(d)*scale}; };
    const Shell left = endpoint(x/2), right = endpoint(x);
    const auto part_of = [&](Zone z, const Shell& s, int rank) {
        if (z.hull >= 0) {
            if (z.side < 0) return rank < 4 ? Low : High;
            return rank == 3 ? Six : Other;
        }
        return r.contains(s, left) || r.contains(s, right) ? Edge : Deep;
    };
    std::array<std::vector<int>, Parts> diff;
    for (auto& v : diff) v.resize(m.n.v.size() + 1);
    std::array<int, Parts> demand{};
    std::array<std::array<int, Parts>, ranks> misses_p{}, misses_n{};
    for (int i = 0; i < int(m.p.v.size()); ++i) {
        if (m.lp[i] < 0) continue;
        const auto& shell = *m.p.v[i];
        const int rank = m.p.rank[i];
        const Zone z = locate(hulls, r, shell);
        const Part part = part_of(z, shell, rank);
        ++demand[part];
        if (z.hull >= 0) ++hulls[z.hull].demand[part];
        if (m.pm[i] < 0) {
            ++misses_p[rank][part];
            if (z.hull >= 0) ++hulls[z.hull].pos_unmatched;
        }
        const int pos = i - m.p.offsets[rank];
        for (const auto& edge : m.routes[rank]) {
            ++diff[part][edge.low[pos]];
            --diff[part][edge.high[pos]];
        }
    }
    const int first6 = m.n.offsets[3], end6 = m.n.offsets[4];
    std::vector<int> base(end6 - first6 + 1), fresh(base.size());
    std::array<int, Parts> running{};
    int overlap = 0, fresh_six = 0, covered = 0;
    for (int i = 0; i < int(m.n.v.size()); ++i) {
        int mask = 0;
        for (int j = 0; j < Parts; ++j) {
            running[j] += diff[j][i];
            if (running[j] > 0) mask |= 1 << j;
        }
        assert((mask != 0) == (m.ln[i] >= 0));
        const auto& shell = *m.n.v[i];
        const int rank = m.n.rank[i];
        if (mask & (interior | collars)) {
            const Zone z = locate(hulls, twice, shell);
            assert(z.hull >= 0);
            auto& h = hulls[z.hull];
            ++h.joint_supply;
            if (mask & bit(Low)) ++h.low_supply;
            else if (mask & bit(High)) ++h.high_fresh;
        }
        if (mask) {
            ++covered;
            overlap += int((mask & (interior | collars)) != 0) +
                int((mask & bit(Edge)) != 0) + int((mask & bit(Deep)) != 0) - 1;
        }
        if ((mask & bit(Six)) && !(mask & reserve)) ++fresh_six;
        if (first6 <= i && i < end6) {
            const int j = i - first6;
            base[j + 1] = base[j] + !(mask & interior);
            fresh[j + 1] = fresh[j] + !(mask & reserve);
        }
        if (m.nm[i] < 0) {
            const Zone z = locate(hulls, r, shell);
            ++misses_n[rank][part_of(z, shell, rank)];
            if (z.hull >= 0) ++hulls[z.hull].neg_unmatched;
        }
    }
    const auto scan = [&](int side) {
        const int start = m.p.offsets[3], end = m.p.offsets[4];
        assert(m.routes[3].empty() || (m.routes[3].size() == 1 && m.routes[3].front().nrank == 3));
        for (int k = 0; k < end - start; ++k) {
            const int j = side == 0 ? end - start - 1 - k : k;
            const Zone z = locate(hulls, r, *m.p.v[start + j]);
            if (z.hull < 0 || z.side != side) continue;
            auto& h = hulls[z.hull];
            const int a = m.routes[3].empty() ? 0 : m.routes[3].front().low[j] - first6;
            const int b = m.routes[3].empty() ? 0 : m.routes[3].front().high[j] - first6;
            const int count = ++h.prefixes[side];
            const int supply = fresh[b] - fresh[a];
            if (h.prev_low[side] >= 0) {
                // The two discarded portions of the previous interval
                // must both have zero fresh supply.
                const int old_a = h.prev_low[side], old_b = h.prev_high[side];
                assert(fresh[std::clamp(a, old_a, old_b)] == fresh[old_a]);
                assert(fresh[old_b] == fresh[std::clamp(b, old_a, old_b)]);
            }
            h.prev_low[side] = a;
            h.prev_high[side] = b;
            h.prefix[side] = std::max(h.prefix[side], count - (base[b] - base[a]));
            h.reserved[side] = std::max(h.reserved[side], count - supply);
            h.failures[side] += count > supply;
        }
    };
    scan(0);
    scan(1);
    int base_peaks = 0, reserved_peaks = 0, cluster_signed = 0, cluster_positive = 0;
    int core_signed = 0, core_positive = 0, cluster_supply = 0;
    for (size_t i = 0; i < hulls.size(); ++i) {
        const auto& h = hulls[i];
        const int core = h.demand[Low] + h.demand[High] - h.low_supply - h.high_fresh;
        const int charge = h.demand[Low] + h.demand[High] + h.demand[Six] + h.demand[Other] - h.joint_supply;
        core_signed += core;
        core_positive += std::max(core, 0);
        cluster_signed += charge;
        cluster_positive += std::max(charge, 0);
        cluster_supply += h.joint_supply;
        base_peaks += h.prefix[0] + h.prefix[1];
        reserved_peaks += h.reserved[0] + h.reserved[1];
        std::cout << "cluster " << x << ' ' << i << ' ' << h.left->product << ' ' << h.right->product;
        for (int j = Low; j <= Other; ++j) std::cout << ' ' << h.demand[j];
        std::cout << ' ' << h.low_supply << ' ' << h.high_fresh << ' ' << h.joint_supply
                  << ' ' << core << ' ' << charge << ' ' << h.prefix[0] << ' ' << h.prefix[1]
                  << ' ' << h.reserved[0] << ' ' << h.reserved[1]
                  << ' ' << h.prefixes[0] << ' ' << h.prefixes[1]
                  << ' ' << h.failures[0] << ' ' << h.failures[1]
                  << ' ' << h.pos_unmatched << ' ' << h.neg_unmatched << '\n';
    }
    const int delta = int(m.p.v.size()) - m.count;
    assert(std::accumulate(demand.begin(), demand.end(), 0) - covered == delta);
    assert(reserved_peaks == demand[Six] - fresh_six);
    const int outside = demand[Edge] + demand[Deep] - (covered - cluster_supply);
    assert(cluster_signed + outside == delta);
    std::cout << "joint " << x << ' ' << raw << ' ' << hulls.size() << ' '
              << core_signed << ' ' << core_positive << ' ' << cluster_signed << ' ' << cluster_positive << ' '
              << overlap << " 0 " << demand[Edge] << ' ' << demand[Deep] << ' ' << outside << ' '
              << demand[Six] << ' ' << fresh_six << ' ' << base_peaks << ' ' << reserved_peaks << ' '
              << delta << ' ' << int(m.n.v.size()) - m.count << ' ' << data.weight(x, m.count) << '\n';
    for (int k = 1; k < ranks; ++k)
        for (int j = 0; j < Parts; ++j)
            if (misses_p[k][j] || misses_n[k][j])
                std::cout << "unmatched " << x << ' ' << 2*k << ' ' << j << ' '
                          << misses_p[k][j] << ' ' << misses_n[k][j] << '\n';
}

int main(int argc, char** argv) {
    for (int j = 1; j < argc; ++j) {
        const int x = std::stoi(argv[j]);
        assert(x > 0 && x <= 500000000);
        const Data data(x, x);
        Match m(data, x, x, Radius(wide(x) * 1151 * 1151, 1000000));
        m.solve();
        hall_certificate(data, m, x, 1151, 1000);
        census(data, m, x);
        std::cout << "census_done " << x << std::endl;
    }
}
