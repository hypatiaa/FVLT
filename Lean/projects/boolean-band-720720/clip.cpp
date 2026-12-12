#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Counts = std::array<int, 16>;
using i64 = int64_t;
using Wide = __int128_t;
constexpr int wheel = 5005;
constexpr int start = 720720, stop = 2000000;
constexpr int left = 68226537, right = 77774198;
constexpr std::array<int, 4> primes{5,7,11,13};
const Counts divisors = [] {
    Counts d{};
    for (int mask = 0; mask < 16; ++mask) {
        d[mask] = 1;
        for (int i = 0; i < 4; ++i) if (mask & (1 << i)) d[mask] *= primes[i];
    }
    return d;
}();

int sign(int mask) { return (std::popcount(unsigned(mask)) & 1) ? -1 : 1; }

struct Prefix { int signedCount = 0, count = 0, band = 0; };
const std::vector<int> points{720720, 1000000, 2000000, 10000000,
    left, 73791943, right, 100000000, 259573633, 500000000};

std::vector<int> breaks(int x) {
    std::vector<int> query;
    for (int d : divisors) {
        query.push_back(x / (2*d));
        query.push_back(x / d);
    }
    std::sort(query.begin(), query.end());
    query.erase(std::unique(query.begin(), query.end()), query.end());
    return query;
}

// At each integer denominator, compute the actual Möbius sign via Euler's sieve.
std::vector<int8_t> moebius(int top) {
    std::vector<int8_t> mu(top+1);
    std::vector<bool> composite(top+1);
    std::vector<int> prime;
    mu[1] = 1;
    for (int n = 2; n <= top; ++n) {
        if (!composite[n]) { prime.push_back(n); mu[n] = -1; }
        for (int p : prime) {
            if (p > top/n) break;
            composite[n*p] = true;
            if (n % p == 0) { mu[n*p] = 0; break; }
            mu[n*p] = -mu[n];
        }
    }
    return mu;
}

struct Peak {
    int worstCut = 1, worstBudget = 0, firstFail = 0, fails = 0, maxAlive = 0, minAlive = 16;
    void add(int x, int b, int alive) {
        if (Wide(b)*b*worstCut > Wide(worstBudget)*worstBudget*x) {
            worstCut = x; worstBudget = b;
        }
        if (i64(b)*b > x) { if (!firstFail) firstFail = x; ++fails; }
        maxAlive = std::max(maxAlive, alive);
        minAlive = std::min(minAlive, alive);
    }
};

// Include the vertex sign of fixed axes in the face value. This makes all face
// values sum directly to the band, and leaves the absolute-value budgets unchanged.
Counts faces(const Counts& signedRows, int mask) {
    Counts f{};
    for (int d = 0; d < 16; ++d) f[d & (15 ^ mask)] += signedRows[d];
    return f;
}

void scan(int lo, int hi, const std::vector<int>& prefix, const std::vector<int>& direct) {
    std::array<Peak, 16> stats{};
    for (int x = lo; x <= hi; ++x) {
        Counts rows{};
        for (int d = 0; d < 16; ++d)
            rows[d] = sign(d) * (prefix[x/divisors[d]] - prefix[x/(2*divisors[d])]);
        assert(std::accumulate(rows.begin(), rows.end(), 0) == direct[x] - direct[x/2]);
        for (int mask = 0; mask < 16; ++mask) {
            const auto f = faces(rows, mask);
            int budget = 0, live = 0;
            for (int n : f) { budget += std::abs(n); live += (n != 0); }
            stats[mask].add(x, budget, live);
        }
    }
    for (int mask = 0; mask < 16; ++mask) {
        const auto p = stats[mask];
        std::cout << "scan " << lo << ' ' << hi << ' ' << mask << ' ' << p.worstCut
                  << ' ' << p.worstBudget << ' ' << p.firstFail << ' ' << p.fails
                  << ' ' << p.minAlive << ' ' << p.maxAlive << '\n';
    }
}

void landmark(int x, const std::vector<int>& queries, const std::vector<Prefix>& data) {
    auto at = [&](int n) -> Prefix {
        const auto i = std::lower_bound(queries.begin(), queries.end(), n);
        assert(i != queries.end() && *i == n);
        return data[i-queries.begin()];
    };
    const auto endpoints = breaks(x);
    Counts rows{};
    for (int i = 0; i < 16; ++i) {
        const int d = divisors[i];
        rows[i] = sign(i) * (at(x/d).signedCount - at(x/(2*d)).signedCount);
    }
    const int v = at(x).band - at(x/2).band;
    assert(v == std::accumulate(rows.begin(), rows.end(), 0));
    std::cout << "band " << x << ' ' << v << ' ' << at(x).count - at(x/2).count;
    for (int n : rows) std::cout << ' ' << n;
    std::cout << '\n';
    for (int mask = 0; mask < 16; ++mask) {
        const auto grouped = faces(rows, mask);
        Counts reconstructed{}, survives{}, balanced{}, positive{}, negative{}, faceBudget{};
        for (size_t j = 1; j < endpoints.size(); ++j) {
            const int low = endpoints[j-1], high = endpoints[j];
            const auto a = at(low), b = at(high);
            if (a.count == b.count) continue;
            const int mass = b.count-a.count, signs = b.signedCount-a.signedCount;
            assert((mass + signs)%2 == 0);
            Counts subtotal{}, taken{};
            for (int k = 0; k < 16; ++k) {
                const int d = divisors[k];
                if (i64(x) < 2*i64(high)*d && i64(high)*d <= x) {
                    const int f = k & (15 ^ mask);
                    subtotal[f] += sign(k);
                    ++taken[f];
                }
            }
            for (int f = 0; f < 16; ++f) if (taken[f]) {
                const int z = subtotal[f];
                reconstructed[f] += z*signs;
                faceBudget[f] += std::abs(z)*mass;
                if (z == 0) { balanced[f] += mass; continue; }
                survives[f] += mass;
                positive[f] += (mass+(z > 0 ? signs : -signs))/2;
                negative[f] += (mass-(z > 0 ? signs : -signs))/2;
            }
        }
        assert(reconstructed == grouped);
        for (int f = 0; f < 16; ++f) if ((f & mask) == 0) {
            assert(positive[f]+negative[f] == survives[f]);
            std::cout << "face " << x << ' ' << mask << ' ' << divisors[f] << ' '
                      << grouped[f] << ' ' << survives[f] << ' ' << balanced[f]
                      << ' ' << positive[f] << ' ' << negative[f] << ' ' << faceBudget[f] << '\n';
        }
    }
}

int main() {
    const auto mu = moebius(points.back());
    std::vector<int> query{0};
    for (int x : points) {
        const auto cut = breaks(x);
        query.insert(query.end(), cut.begin(), cut.end());
    }
    std::sort(query.begin(), query.end());
    query.erase(std::unique(query.begin(), query.end()), query.end());
    std::vector<Prefix> values(query.size());
    std::vector<int> prefix(right+1), direct(right+1);
    std::array<bool, 30030> eligible{};
    for (int i = 0; i < 30030; ++i) eligible[i] = std::gcd(i,6*wheel) == 1;
    Prefix acc;
    size_t next = 1;
    for (int n = 1; n <= points.back(); ++n) {
        if ((n%2) && (n%3)) {
            acc.band += mu[n];
            if (eligible[n%30030]) { acc.signedCount += mu[n]; acc.count += (mu[n]!=0); }
        }
        if (n <= right) { prefix[n] = acc.signedCount; direct[n] = acc.band; }
        if (next < query.size() && query[next] == n) values[next++] = acc;
    }
    assert(next == query.size());
    for (int x : points) landmark(x, query, values);
    scan(start, stop, prefix, direct);
    scan(left, right, prefix, direct);
}
