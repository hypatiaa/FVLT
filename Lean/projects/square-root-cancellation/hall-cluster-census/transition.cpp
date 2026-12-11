#define main transport_sweep_main
#include "rank_transport_policy3_base.cpp"
#undef main

// Keep the narrow graph's demand set and core endpoints fixed. Each
// neighbor is counted once per union, even when several sources reach it.
enum Kind { Low, High8, High10, HighRest, Collar6, Other, Kinds };
constexpr int bit(Kind k) { return 1 << k; }
constexpr int core = bit(Low) | bit(High8) | bit(High10) | bit(HighRest);
constexpr int high = bit(High8) | bit(High10) | bit(HighRest);

struct Hull { const Shell* first; const Shell* last; };

std::vector<Hull> hulls(const Match& m) {
    const Radius four(16*m.rho.num, m.rho.den);
    std::vector<Hull> result;
    for (int i = m.p.offsets[2]; i < m.p.offsets[3]; ++i) {
        if (m.lp[i] < 0) continue;
        const auto* s = m.p.v[i];
        if (result.empty() || !four.contains(*result.back().last, *s))
            result.push_back({s, s});
        else
            result.back().last = s;
    }
    return result;
}

int locate(const std::vector<Hull>& hs, const Radius& radius, const Shell& s) {
    const auto it = std::lower_bound(hs.begin(), hs.end(), s.product,
        [](const Hull& h, u64 product) { return h.last->product < product; });
    if (it != hs.end() && (s.product >= it->first->product || radius.contains(s, *it->first)))
        return int(it - hs.begin());
    if (it != hs.begin() && radius.contains(s, *std::prev(it)->last))
        return int(std::prev(it) - hs.begin());
    return -1;
}

Kind classify(const Hull* h, const Shell& s, int rank) {
    if (!h) return Other;
    if (s.product < h->first->product || s.product > h->last->product)
        return rank == 3 ? Collar6 : Other;
    if (rank < 4) return Low;
    if (rank == 4) return High8;
    if (rank == 5) return High10;
    return HighRest;
}

std::vector<uint8_t> support_masks(const Match& m, const std::vector<int>& selected) {
    std::array<std::vector<int>, Kinds> diff;
    for (auto& d : diff) d.resize(m.n.v.size() + 1);
    for (int i = 0; i < int(m.p.v.size()); ++i) {
        const int k = selected[i];
        if (k < 0) continue;
        const int rank = m.p.rank[i], j = i - m.p.offsets[rank];
        for (const auto& row : m.routes[rank]) {
            ++diff[k][row.low[j]];
            --diff[k][row.high[j]];
        }
    }
    std::array<int, Kinds> running{};
    std::vector<uint8_t> result(m.n.v.size());
    for (int i = 0; i < int(m.n.v.size()); ++i) {
        for (int k = 0; k < Kinds; ++k) {
            running[k] += diff[k][i];
            assert(running[k] >= 0);
            if (running[k]) result[i] |= 1 << k;
        }
    }
    return result;
}

int count_neighbor(const std::vector<uint8_t>& masks, int group) {
    return int(std::count_if(masks.begin(), masks.end(),
        [&](int mask) { return (mask & group) != 0; }));
}

void fixed_cut(const Match& narrow, const Match& wide_graph) {
    const auto hs = hulls(narrow);
    const Radius twice(4*wide_graph.rho.num, wide_graph.rho.den);
    for (size_t i = 1; i < hs.size(); ++i)
        assert(!Radius(16*wide_graph.rho.num, wide_graph.rho.den).contains(*hs[i-1].last, *hs[i].first));
    assert(narrow.p.v == wide_graph.p.v && narrow.n.v == wide_graph.n.v);
    for (size_t h = 0; h < hs.size(); ++h)
        std::cout << "hull " << h << ' ' << hs[h].first->product << ' ' << hs[h].last->product << '\n';

    std::vector<int> selected(narrow.p.v.size(), -1);
    std::vector<std::array<int, Kinds>> demand(hs.size() + 1);
    std::array<std::array<int, 3>, ranks> change{};
    // One sorted list per source rank and kind makes added identities auditable.
    std::array<std::array<std::vector<const Shell*>, ranks>, Kinds> donors;
    for (int i = 0; i < int(narrow.p.v.size()); ++i) {
        const int rank = narrow.p.rank[i];
        const bool a = narrow.lp[i] >= 0, b = wide_graph.lp[i] >= 0;
        if (a || b) ++change[rank][a && b ? 0 : a ? 1 : 2];
        if (!a) continue;
        const auto& s = *narrow.p.v[i];
        const int h = locate(hs, narrow.rho, s);
        const auto kind = classify(h < 0 ? nullptr : &hs[h], s, rank);
        selected[i] = kind;
        ++demand[h < 0 ? hs.size() : size_t(h)][kind];
        donors[kind][rank].push_back(&s);
    }
    const int size = int(std::count_if(selected.begin(), selected.end(), [](int k) { return k >= 0; }));
    const auto old = support_masks(narrow, selected);
    const auto now = support_masks(wide_graph, selected);
    std::vector<std::array<int, 4>> counts(hs.size() + 1);
    std::array<std::array<std::array<int, 1 << Kinds>, 2>, ranks> gains{};
    for (int j = 0; j < int(narrow.n.v.size()); ++j) {
        assert((old[j] != 0) == (narrow.ln[j] >= 0));
        assert((old[j] & now[j]) == old[j]);
        if (!now[j]) continue;
        const auto& s = *narrow.n.v[j];
        const int rank = narrow.n.rank[j];
        const int h = locate(hs, twice, s);
        auto& c = counts[h < 0 ? hs.size() : size_t(h)];
        c[0] += (old[j] & core) != 0;
        c[1] += (now[j] & core) != 0;
        c[2] += old[j] != 0;
        ++c[3];
        const bool new_core = (now[j] & core) && !(old[j] & core);
        const bool new_full = !old[j];
        if (!new_core && !new_full) continue;
        if (new_core) ++gains[rank][0][now[j]];
        if (new_full) ++gains[rank][1][now[j]];
        std::cout << "neighbor " << h << ' ' << s.q << ' ' << s.r << ' ' << 2*rank << ' '
                  << int(old[j]) << ' ' << int(now[j]) << '\n';
        for (int kind = 0; kind < Kinds; ++kind) {
            if (!(now[j] & (1 << kind))) continue;
            const Shell* proof = nullptr;
            int source_rank = -1;
            for (int p = 1; p < ranks && !proof; ++p) {
                if (!allowed(p, rank)) continue;
                const auto& sources = donors[kind][p];
                const auto it = std::lower_bound(sources.begin(), sources.end(), s.product,
                    [](const Shell* a, u64 product) { return a->product < product; });
                if (it != sources.end() && wide_graph.rho.contains(**it, s)) proof = *it;
                else if (it != sources.begin() && wide_graph.rho.contains(**std::prev(it), s))
                    proof = *std::prev(it);
                if (proof) source_rank = p;
            }
            assert(proof);
            std::cout << "donor " << s.q << ' ' << s.r << ' ' << kind << ' ' << 2*source_rank
                      << ' ' << proof->q << ' ' << proof->r << '\n';
        }
    }
    int interior_size = 0;
    for (size_t h = 0; h < demand.size(); ++h) {
        const auto& d = demand[h];
        interior_size += d[Low] + d[High8] + d[High10] + d[HighRest];
        std::cout << "cluster " << (h < hs.size() ? int(h) : -1);
        for (int n : d) std::cout << ' ' << n;
        for (int n : counts[h]) std::cout << ' ' << n;
        std::cout << '\n';
    }
    for (int k = 1; k < ranks; ++k) {
        const auto& r = change[k];
        if (r[0] || r[1] || r[2]) std::cout << "selected " << 2*k << ' ' << r[0]
                                            << ' ' << r[1] << ' ' << r[2] << '\n';
        for (int what = 0; what < 2; ++what)
            for (int mask = 1; mask < 1 << Kinds; ++mask)
                if (const int count = gains[k][what][mask])
                    std::cout << "gain " << 2*k << ' ' << what << ' ' << mask << ' ' << count << '\n';
    }
    const int full_old = size - count_neighbor(old, -1);
    const int full_new = size - count_neighbor(now, -1);
    const int core_old = interior_size - count_neighbor(old, core);
    const int core_new = interior_size - count_neighbor(now, core);
    assert(full_old == int(narrow.p.v.size()) - narrow.count);
    assert(full_new <= int(wide_graph.p.v.size()) - wide_graph.count);
    std::cout << "fixed " << interior_size << ' ' << size << ' ' << core_old << ' '
              << core_new << ' ' << full_old << ' ' << full_new << std::endl;
}

void certify(const Data& data, Match& m, int x, int numerator, int denominator) {
    const auto checked = m.verify(x, x, u64(numerator)*numerator, u64(denominator)*denominator);
    assert(checked.matching[0] == m.count && checked.cover[0] == m.count);
    const int p = int(m.p.v.size()), n = int(m.n.v.size());
    std::cout << "point " << numerator << ' ' << denominator << ' ' << p << ' ' << n << ' '
              << m.count << ' ' << p-m.count << ' ' << n-m.count << ' '
              << data.weight(x, m.count) << std::endl;
}

int main() {
    constexpr int x = 50000000, denominator = 1000, budget = 7071;
    static_assert(budget*budget <= x && (budget+1)*(budget+1) > x);
    const Data data(x, x);
    auto solve = [&](int numerator, const Match* seed = nullptr) {
        auto m = std::make_unique<Match>(data, x, x,
            Radius(wide(x)*numerator*numerator, u64(denominator)*denominator));
        if (seed) m->seed(*seed);
        m->solve();
        certify(data, *m, x, numerator, denominator);
        return m;
    };
    auto narrow = solve(1151), wide = solve(1250, narrow.get());
    fixed_cut(*narrow, *wide);
    int lo = 1151, hi = 1250;
    narrow.reset();
    while (hi - lo > 1) {
        const int mid = (lo + hi)/2;
        auto m = solve(mid, wide.get());
        if (data.weight(x, m->count) <= budget) {
            hi = mid;
            wide = std::move(m);
        } else {
            lo = mid;
        }
    }
    std::cout << "bracket " << lo << ' ' << hi << ' ' << denominator << std::endl;
}
