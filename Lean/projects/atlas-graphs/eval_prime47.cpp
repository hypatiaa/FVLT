#include <bits/stdc++.h>
using namespace std;
using i64 = long long;

int chi5(i64 n) {
    i64 r = n % 5;
    if (r == 1 || r == 4) return 1;
    if (r == 2 || r == 3) return -1;
    return 0;
}

bool cop_filter(int n) {
    return (n % 2 != 0 && n % 3 != 0 && n % 5 != 0 &&
            n % 7 != 0 && n % 11 != 0 && n % 13 != 0 && n % 19 != 0);
}

vector<pair<int,int>> make_pairs(const vector<int>& ok_primes, int hi, int max_pairs, bool rev) {
    vector<int> ps;
    for (int p : ok_primes) {
        if (p > hi) break;
        ps.push_back(p);
    }
    if (rev) reverse(ps.begin(), ps.end());
    vector<int> pos_q, neg_q;
    vector<pair<int,int>> res;
    for (int p : ps) {
        int s = chi5(p);
        if (s == 1) {
            if (!neg_q.empty()) {
                int o = neg_q.back(); neg_q.pop_back();
                res.push_back({min(p, o), max(p, o)});
                if (max_pairs > 0 && (int)res.size() >= max_pairs) break;
            } else pos_q.push_back(p);
        } else {
            if (!pos_q.empty()) {
                int o = pos_q.back(); pos_q.pop_back();
                res.push_back({min(p, o), max(p, o)});
                if (max_pairs > 0 && (int)res.size() >= max_pairs) break;
            } else neg_q.push_back(p);
        }
    }
    return res;
}

int main() {
    const int MAXN = 10000000;
    vector<int> spf(MAXN + 1, 0);
    vector<int8_t> mu(MAXN + 1, 0);
    vector<int> primes, ok_primes;
    mu[1] = 1;
    for (int i = 2; i <= MAXN; ++i) {
        if (spf[i] == 0) {
            spf[i] = i; primes.push_back(i); mu[i] = -1;
            if (cop_filter(i)) ok_primes.push_back(i);
        }
        for (int p : primes) {
            i64 v = 1LL * i * p;
            if (v > MAXN) break;
            spf[v] = p;
            if (i % p == 0) { mu[v] = 0; break; }
            mu[v] = -mu[i];
        }
    }

    vector<int> Ns = {2000000, 10000000};
    vector<pair<int,int>> fix5 = {{17,29}, {23,31}, {37,41}, {43,59}, {47,61}};
    for (auto [a, b] : fix5) assert(chi5(a) == -chi5(b) && cop_filter(a) && cop_filter(b));
    auto grow50 = make_pairs(ok_primes, MAXN, 50, false);

    vector<int> pair_idx(MAXN + 1, -1), partner(MAXN + 1, 0);
    vector<long long> targets;

    cout << "{\n  \"cutoffs\": [\n";
    for (size_t ni = 0; ni < Ns.size(); ++ni) {
        int N = Ns[ni];
        int sqN = (int)floor(sqrt((double)N));
        auto hd_dec = make_pairs(ok_primes, N, -1, true);

        // 1. Exact Q(N), F(N), and least-allowed-prime split G(N/p, p)
        i64 Q = 0, F = 0;
        // Map least allowed prime p -> signed sum of f(r) for ok r <= N with P-(r) = p
        // Notice: sum_{r<=N, P-(r)=p} f(r) = (-chi5(p)) * G(N/p, p), so |sum| = |G(N/p, p)|!
        vector<i64> lp_sum(N + 1, 0);
        i64 pi_ok_N = 0, pi_ok_tail = 0;
        for (int r = 1; r <= N; ++r) {
            if (mu[r] == 0 || !cop_filter(r)) continue;
            Q++;
            int val = (int)mu[r] * chi5(r);
            F += val;
            if (r > 1) {
                int p = spf[r];
                lp_sum[p] += val;
                if (p == r) {
                    pi_ok_N++;
                    if (p > sqN) pi_ok_tail++;
                }
            }
        }
        i64 lp_check = 1; // r = 1 contributes +1
        i64 C_lp = 1, C_lp_small = 1, C_lp_tail = 0;
        for (int p : ok_primes) {
            if (p > N) break;
            lp_check += lp_sum[p];
            C_lp += llabs(lp_sum[p]);
            if (p <= sqN) C_lp_small += llabs(lp_sum[p]);
            else C_lp_tail += llabs(lp_sum[p]);
        }
        assert(lp_check == F);
        assert(C_lp_tail == pi_ok_tail);

        // 2. Prefix first-hit involution evaluator
        auto eval_pairs = [&](const string& label, const vector<pair<int,int>>& P) {
            fill(pair_idx.begin(), pair_idx.end(), -1);
            for (int i = 0; i < (int)P.size(); ++i) {
                int a = P[i].first, b = P[i].second;
                pair_idx[a] = i; partner[a] = b;
                pair_idx[b] = i; partner[b] = a;
            }
            i64 matched = 0, unhit = 0, leak = 0;
            i64 s_matched = 0, s_unhit = 0, s_leak = 0;
            vector<int> facs;
            for (int r = 1; r <= N; ++r) {
                if (mu[r] == 0 || !cop_filter(r)) continue;
                int val = (int)mu[r] * chi5(r);
                facs.clear();
                int tmp = r;
                while (tmp > 1) { int p = spf[tmp]; facs.push_back(p); tmp /= p; }
                int best_i = INT_MAX, best_p = 0, best_q = 0;
                for (int p : facs) {
                    int idx = pair_idx[p];
                    if (idx == -1 || idx >= best_i) continue;
                    int q = partner[p];
                    if (r % q == 0) continue;
                    best_i = idx; best_p = p; best_q = q;
                }
                if (best_i == INT_MAX) {
                    unhit++; s_unhit += val;
                } else {
                    i64 sw = (i64)(r / best_p) * best_q;
                    if (sw <= N) { matched++; s_matched += val; }
                    else { leak++; s_leak += val; }
                }
            }
            assert(s_matched == 0);
            assert(s_unhit + s_leak == F);
            assert(matched + unhit + leak == Q);
            assert(llabs(F) <= unhit + leak);
            return tuple(P.size(), matched, unhit, leak, s_unhit, s_leak);
        };

        auto r_fix5 = eval_pairs("fix5", fix5);
        auto r_grow50 = eval_pairs("grow50", grow50);
        auto r_hd = eval_pairs("hd_dec", hd_dec);

        auto to_ppm = [&](i64 v) { return llround(1e6 * (double)v / (double)Q); };
        targets.push_back(to_ppm(get<2>(r_fix5)));
        targets.push_back(to_ppm(get<3>(r_fix5)));
        targets.push_back(to_ppm(C_lp));
        targets.push_back(to_ppm(get<2>(r_hd)));
        targets.push_back(to_ppm(get<3>(r_hd)));
        targets.push_back(to_ppm(llabs(F)));

        if (ni) cout << ",\n";
        cout << "    {\"N\": " << N << ", \"Q\": " << Q << ", \"F\": " << F
             << ", \"absF_ppm\": " << to_ppm(llabs(F))
             << ", \"pi_ok\": " << pi_ok_N << ", \"pi_ok_tail\": " << pi_ok_tail
             << ", \"lp\": {\"C_lp\": " << C_lp << ", \"C_lp_ppm\": " << to_ppm(C_lp)
             << ", \"C_lp_small\": " << C_lp_small << ", \"C_lp_tail\": " << C_lp_tail << "}"
             << ", \"fix5\": {\"k\": " << get<0>(r_fix5) << ", \"matched\": " << get<1>(r_fix5)
             << ", \"unhit\": " << get<2>(r_fix5) << ", \"leak\": " << get<3>(r_fix5)
             << ", \"unhit_ppm\": " << to_ppm(get<2>(r_fix5)) << ", \"leak_ppm\": " << to_ppm(get<3>(r_fix5))
             << ", \"s_unhit\": " << get<4>(r_fix5) << ", \"s_leak\": " << get<5>(r_fix5) << "}"
             << ", \"grow50\": {\"k\": " << get<0>(r_grow50) << ", \"matched\": " << get<1>(r_grow50)
             << ", \"unhit\": " << get<2>(r_grow50) << ", \"leak\": " << get<3>(r_grow50)
             << ", \"unhit_ppm\": " << to_ppm(get<2>(r_grow50)) << ", \"leak_ppm\": " << to_ppm(get<3>(r_grow50))
             << ", \"s_unhit\": " << get<4>(r_grow50) << ", \"s_leak\": " << get<5>(r_grow50) << "}"
             << ", \"hd_dec\": {\"k\": " << get<0>(r_hd) << ", \"matched\": " << get<1>(r_hd)
             << ", \"unhit\": " << get<2>(r_hd) << ", \"leak\": " << get<3>(r_hd)
             << ", \"unhit_ppm\": " << to_ppm(get<2>(r_hd)) << ", \"leak_ppm\": " << to_ppm(get<3>(r_hd))
             << ", \"s_unhit\": " << get<4>(r_hd) << ", \"s_leak\": " << get<5>(r_hd) << "}}";
    }
    cout << "\n  ],\n  \"targets\": [";
    for (size_t i = 0; i < targets.size(); ++i) { if (i) cout << ", "; cout << targets[i]; }
    cout << "]\n}\n";
    return 0;
}
