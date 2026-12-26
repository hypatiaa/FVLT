
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;

static inline int chi5(int n) {
    int r = n % 5;
    if (r == 1 || r == 4) return 1;
    if (r == 2 || r == 3) return -1;
    return 0;
}

static inline bool cop_filter(int n) {
    return (n % 2 != 0 && n % 3 != 0 && n % 5 != 0 &&
            n % 7 != 0 && n % 11 != 0 && n % 13 != 0 && n % 19 != 0);
}

struct Dinic {
    struct Edge { int to, rev, cap; };
    int N;
    vector<vector<Edge>> G;
    vector<int> level, ptr;

    Dinic(int n) : N(n), G(n), level(n), ptr(n) {}

    void add_edge(int u, int v, int cap) {
        G[u].push_back({v, (int)G[v].size(), cap});
        G[v].push_back({u, (int)G[u].size() - 1, 0});
    }

    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (const auto& e : G[u]) {
                if (e.cap > 0 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q.push(e.to);
                }
            }
        }
        return level[t] >= 0;
    }

    int dfs(int u, int t, int pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int& cid = ptr[u]; cid < (int)G[u].size(); ++cid) {
            auto& e = G[u][cid];
            if (level[e.to] != level[u] + 1 || e.cap == 0) continue;
            int tr = dfs(e.to, t, min(pushed, e.cap));
            if (tr == 0) continue;
            e.cap -= tr;
            G[e.to][e.rev].cap += tr;
            return tr;
        }
        return 0;
    }

    int max_flow(int s, int t) {
        int flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (int pushed = dfs(s, t, 1e9)) {
                flow += pushed;
            }
        }
        return flow;
    }

    vector<char> reachable(int s) {
        vector<char> vis(N, 0);
        queue<int> q;
        vis[s] = 1; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (const auto& e : G[u]) {
                if (e.cap > 0 && !vis[e.to]) {
                    vis[e.to] = 1;
                    q.push(e.to);
                }
            }
        }
        return vis;
    }
};

struct LayerResult {
    int k;
    int V_size;
    int F_k;
    int match_size;
    int cover_size;
    int U_min;
    int G_gap;
    bool verified;
};

struct CutoffResult {
    int X;
    int V_total;
    int F_total;
    int B_chi5;
    int match_total;
    int cover_total;
    int U_min;
    int G_gap;
    int below_sqrt;
    bool verified;
    vector<LayerResult> layers;
};

CutoffResult solve_cutoff(int X, const vector<int>& spf, const vector<int8_t>& mu) {
    // Group eligible squarefree n <= X by omega(n)
    vector<vector<int>> layer_nodes(10);
    vector<int8_t> sign_of(X + 1, 0);
    int V_total = 0, F_total = 0;

    for (int n = 1; n <= X; ++n) {
        if (mu[n] == 0 || !cop_filter(n)) continue;
        int w = (int)mu[n] * chi5(n);
        sign_of[n] = (int8_t)w;
        int k = 0, tmp = n;
        while (tmp > 1) { int p = spf[tmp]; tmp /= p; k++; }
        if ((int)layer_nodes.size() <= k) layer_nodes.resize(k + 1);
        layer_nodes[k].push_back(n);
        V_total++;
        F_total += w;
    }

    CutoffResult res;
    res.X = X;
    res.V_total = V_total;
    res.F_total = F_total;
    res.B_chi5 = 0;
    res.match_total = 0;
    res.cover_total = 0;
    res.U_min = 0;
    res.G_gap = 0;
    res.verified = true;

    for (int k = 0; k < (int)layer_nodes.size(); ++k) {
        const auto& nodes = layer_nodes[k];
        if (nodes.empty()) continue;

        vector<int> L, R;
        for (int n : nodes) {
            if (sign_of[n] > 0) L.push_back(n);
            else R.push_back(n);
        }
        int F_k = (int)L.size() - (int)R.size();
        res.B_chi5 += abs(F_k);

        LayerResult lr;
        lr.k = k;
        lr.V_size = (int)nodes.size();
        lr.F_k = F_k;

        if (k == 0) {
            lr.match_size = 0;
            lr.cover_size = 0;
            lr.U_min = (int)nodes.size();
            lr.G_gap = 0;
            lr.verified = (nodes.size() == 1 && nodes[0] == 1);
        } else if (k == 1) {
            int m = min((int)L.size(), (int)R.size());
            lr.match_size = m;
            lr.cover_size = m;
            lr.U_min = (int)nodes.size() - 2 * m;
            lr.G_gap = (lr.U_min - abs(F_k)) / 2;
            // Verify: all pairs (L[i], R[i]) are distinct primes with opposite chi5
            bool ok = (lr.G_gap == 0);
            for (int i = 0; i < m; ++i) {
                if (chi5(L[i]) != -chi5(R[i])) { ok = false; break; }
            }
            lr.verified = ok;
        } else {
            // Compact cofactor-bucket flow network for layer k >= 2
            // Map cofactor m -> bitmask (1=has L, 2=has R)
            unordered_map<int, int> bmask;
            bmask.reserve(nodes.size() * 2);
            auto extract_cofactors = [&](int n, int out[10]) {
                int cnt = 0, tmp = n;
                while (tmp > 1) {
                    int p = spf[tmp];
                    tmp /= p;
                    out[cnt++] = n / p;
                }
                return cnt;
            };
            int cofs[10];
            for (int n : L) {
                int c = extract_cofactors(n, cofs);
                for (int i = 0; i < c; ++i) bmask[cofs[i]] |= 1;
            }
            for (int n : R) {
                int c = extract_cofactors(n, cofs);
                for (int i = 0; i < c; ++i) bmask[cofs[i]] |= 2;
            }
            unordered_map<int, int> bid;
            bid.reserve(bmask.size());
            int num_b = 0;
            for (const auto& kv : bmask) {
                if (kv.second == 3) {
                    bid[kv.first] = num_b++;
                }
            }

            int nL = (int)L.size(), nR = (int)R.size();
            int S = 0, T = 1;
            int offL = 2, offR = 2 + nL, offB = 2 + nL + nR;
            int total_nodes = offB + num_b;
            Dinic dinic(total_nodes);
            const int INF = 1e9;

            for (int i = 0; i < nL; ++i) {
                dinic.add_edge(S, offL + i, 1);
                int c = extract_cofactors(L[i], cofs);
                for (int j = 0; j < c; ++j) {
                    auto it = bid.find(cofs[j]);
                    if (it != bid.end()) {
                        dinic.add_edge(offL + i, offB + it->second, INF);
                    }
                }
            }
            for (int i = 0; i < nR; ++i) {
                dinic.add_edge(offR + i, T, 1);
                int c = extract_cofactors(R[i], cofs);
                for (int j = 0; j < c; ++j) {
                    auto it = bid.find(cofs[j]);
                    if (it != bid.end()) {
                        dinic.add_edge(offB + it->second, offR + i, INF);
                    }
                }
            }

            int flow = dinic.max_flow(S, T);
            auto reach = dinic.reachable(S);

            // Build vertex cover C from min-cut:
            // C_L = {i : !reach[offL + i]}, C_R = {i : reach[offR + i]}
            vector<char> in_cover_L(nL, 0), in_cover_R(nR, 0);
            int cover_sz = 0;
            for (int i = 0; i < nL; ++i) if (!reach[offL + i]) { in_cover_L[i] = 1; cover_sz++; }
            for (int i = 0; i < nR; ++i) if (reach[offR + i]) { in_cover_R[i] = 1; cover_sz++; }

            // INDEPENDENT VERIFICATION 1: Extract explicit matching pairs from flow
            vector<vector<int>> b_in(num_b), b_out(num_b);
            for (int i = 0; i < nL; ++i) {
                for (const auto& e : dinic.G[offL + i]) {
                    if (e.to >= offB) {
                        int used = INF - e.cap;
                        if (used > 0) {
                            if (used != 1) { res.verified = false; }
                            b_in[e.to - offB].push_back(L[i]);
                        }
                    }
                }
            }
            for (int b = 0; b < num_b; ++b) {
                for (const auto& e : dinic.G[offB + b]) {
                    if (e.to >= offR && e.to < offB) {
                        int used = INF - e.cap;
                        if (used > 0) {
                            if (used != 1) { res.verified = false; }
                            b_out[b].push_back(R[e.to - offR]);
                        }
                    }
                }
            }

            bool ok = (cover_sz == flow);
            int pair_count = 0;
            unordered_set<int> used_v;
            used_v.reserve(2 * flow + 16);
            for (int b = 0; b < num_b; ++b) {
                if (b_in[b].size() != b_out[b].size()) { ok = false; break; }
                for (size_t j = 0; j < b_in[b].size(); ++j) {
                    int u = b_in[b][j], v = b_out[b][j];
                    int g = std::gcd(u, v);
                    int pu = u / g, pv = v / g;
                    if (u == v || sign_of[u] != 1 || sign_of[v] != -1) { ok = false; break; }
                    if (spf[pu] != pu || spf[pv] != pv || chi5(pu) != -chi5(pv)) { ok = false; break; }
                    if (!used_v.insert(u).second || !used_v.insert(v).second) { ok = false; break; }
                    pair_count++;
                }
                if (!ok) break;
            }
            if (pair_count != flow) ok = false;

            // INDEPENDENT VERIFICATION 2: Check vertex cover against ALL cofactors (even compressed ones!)
            unordered_map<int, int8_t> uncov_sign;
            uncov_sign.reserve(nodes.size());
            for (int i = 0; i < nL; ++i) {
                if (in_cover_L[i]) continue;
                int c = extract_cofactors(L[i], cofs);
                for (int j = 0; j < c; ++j) {
                    auto [it, ins] = uncov_sign.emplace(cofs[j], 1);
                    if (!ins && it->second != 1) ok = false;
                }
            }
            for (int i = 0; i < nR; ++i) {
                if (in_cover_R[i]) continue;
                int c = extract_cofactors(R[i], cofs);
                for (int j = 0; j < c; ++j) {
                    auto [it, ins] = uncov_sign.emplace(cofs[j], -1);
                    if (!ins && it->second != -1) ok = false;
                }
            }

            lr.match_size = flow;
            lr.cover_size = cover_sz;
            lr.U_min = (int)nodes.size() - 2 * flow;
            lr.G_gap = (lr.U_min - abs(F_k)) / 2;
            if ((lr.U_min - abs(F_k)) % 2 != 0 || lr.G_gap < 0) ok = false;
            lr.verified = ok;
        }

        res.match_total += lr.match_size;
        res.cover_total += lr.cover_size;
        res.U_min += lr.U_min;
        res.G_gap += lr.G_gap;
        if (!lr.verified) res.verified = false;
        res.layers.push_back(lr);
    }

    res.below_sqrt = ((i64)res.U_min * (i64)res.U_min < (i64)X) ? 1 : 0;
    return res;
}

int main(int argc, char** argv) {
    vector<int> Xs;
    for (int i = 1; i < argc; ++i) Xs.push_back(stoi(argv[i]));
    if (Xs.empty()) Xs = {500000, 1500000, 4000000, 15000000};
    int MAXN = *max_element(Xs.begin(), Xs.end());

    vector<int> spf(MAXN + 1, 0);
    vector<int8_t> mu(MAXN + 1, 0);
    vector<int> primes;
    mu[1] = 1;
    for (int i = 2; i <= MAXN; ++i) {
        if (spf[i] == 0) {
            spf[i] = i; primes.push_back(i); mu[i] = -1;
        }
        for (int p : primes) {
            i64 v = 1LL * i * p;
            if (v > MAXN) break;
            spf[v] = p;
            if (i % p == 0) { mu[v] = 0; break; }
            mu[v] = -mu[i];
        }
    }

    cout << "[\n";
    for (size_t idx = 0; idx < Xs.size(); ++idx) {
        auto r = solve_cutoff(Xs[idx], spf, mu);
        cout << "  {\"X\": " << r.X
             << ", \"V\": " << r.V_total
             << ", \"F\": " << r.F_total
             << ", \"B_chi5\": " << r.B_chi5
             << ", \"match\": " << r.match_total
             << ", \"cover\": " << r.cover_total
             << ", \"U_min\": " << r.U_min
             << ", \"G_gap\": " << r.G_gap
             << ", \"below_sqrt\": " << r.below_sqrt
             << ", \"verified\": " << (r.verified ? "true" : "false")
             << ", \"layers\": [";
        for (size_t j = 0; j < r.layers.size(); ++j) {
            const auto& l = r.layers[j];
            cout << "{\"k\": " << l.k << ", \"V\": " << l.V_size
                 << ", \"F\": " << l.F_k << ", \"match\": " << l.match_size
                 << ", \"cover\": " << l.cover_size << ", \"U_min\": " << l.U_min
                 << ", \"G_gap\": " << l.G_gap
                 << ", \"verified\": " << (l.verified ? "true" : "false") << "}";
            if (j + 1 < r.layers.size()) cout << ", ";
        }
        cout << "]}";
        if (idx + 1 < Xs.size()) cout << ",";
        cout << "\n";
    }
    cout << "]\n";
    return 0;
}
