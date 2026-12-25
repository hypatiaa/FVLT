#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using i128 = __int128_t;

int main() {
    const i64 MAXN = 401211790;
    const int LIM = (int)sqrt((double)MAXN) + 2;
    vector<char> is_comp(LIM + 1, 0);
    vector<int> primes;
    for (int i = 2; i <= LIM; ++i) {
        if (!is_comp[i]) {
            primes.push_back(i);
            for (i64 j = 1LL * i * i; j <= LIM; j += i) is_comp[j] = 1;
        }
    }

    // Check calibration points AND 6 fresh points
    vector<i64> calXs = {23, 24, 100, 1000, 10000, 100000};
    vector<i64> freshXs = {131695105, 160000000, 210000000, 270000000, 340000000, 401211790};
    vector<i64> allXs = calXs;
    allXs.insert(allXs.end(), freshXs.begin(), freshXs.end());

    // We need prefix sums of A, B, C, D at X and X/2 for every X in allXs!
    vector<i64> pts;
    for (i64 X : allXs) {
        pts.push_back(X / 2);
        pts.push_back(X);
    }
    sort(pts.begin(), pts.end());
    pts.erase(unique(pts.begin(), pts.end()), pts.end());

    struct Pref { i64 A = 0, B = 0, C = 0, D = 0; };
    map<i64, Pref> pref;

    // Also compute 20 random-sign controls on the EXACT SAME squarefree support for each fresh X!
    const int NCTRL = 20;
    vector<array<i64, 3>> rA(freshXs.size()), rB(freshXs.size()), rC(freshXs.size());
    // Store 20 draws per fresh X: rABC[xi][draw][cls]
    vector<vector<array<i64, 3>>> ctrl(freshXs.size(), vector<array<i64, 3>>(NCTRL, {0, 0, 0}));
    mt19937_64 rng(20261225ULL);

    const i64 SEG = 1 << 20; // 1M segment
    vector<int8_t> mu(SEG);
    vector<int> prod(SEG); // partial product of small prime factors

    Pref cur;
    size_t pi = 0;
    while (pi < pts.size() && pts[pi] == 0) { pref[0] = cur; ++pi; }

    for (i64 L = 1; L <= MAXN; L += SEG) {
        i64 R = min(MAXN, L + SEG - 1);
        i64 len = R - L + 1;
        fill(mu.begin(), mu.begin() + len, 1);
        fill(prod.begin(), prod.begin() + len, 1);

        for (int p : primes) {
            i64 p2 = 1LL * p * p;
            if (p > R) break;
            // Mark multiples of p
            i64 start = ((L + p - 1) / p) * p;
            for (i64 x = start; x <= R; x += p) {
                i64 idx = x - L;
                mu[idx] = -mu[idx];
                prod[idx] *= p;
            }
            // Zero multiples of p^2
            if (p2 <= R) {
                i64 s2 = ((L + p2 - 1) / p2) * p2;
                for (i64 x = s2; x <= R; x += p2) mu[x - L] = 0;
            }
        }

        // Determine which fresh intervals overlap [L, R]
        vector<int> activeFresh;
        for (size_t fi = 0; fi < freshXs.size(); ++fi) {
            i64 lo = freshXs[fi] / 2 + 1, hi = freshXs[fi];
            if (hi >= L && lo <= R) activeFresh.push_back((int)fi);
        }

        for (i64 idx = 0; idx < len; ++idx) {
            i64 n = L + idx;
            int8_t m = mu[idx];
            if (m != 0 && prod[idx] < n) m = -m; // one remaining prime factor > LIM

            if (m != 0 && (n % 2 != 0) && (n % 3 != 0)) {
                int r9 = (int)(n % 9);
                int cls = (r9 == 1 || r9 == 8) ? 0 : ((r9 == 2 || r9 == 7) ? 1 : 2);
                cur.D += 1;
                if (cls == 0) cur.A += m;
                else if (cls == 1) cur.B += m;
                else cur.C += m;

                if (!activeFresh.empty()) {
                    uint64_t bits = rng(); // 64 independent random bits -> 20 signs
                    for (int fi : activeFresh) {
                        if (n > freshXs[fi] / 2 && n <= freshXs[fi]) {
                            for (int d = 0; d < NCTRL; ++d) {
                                int sgn = ((bits >> d) & 1ULL) ? 1 : -1;
                                ctrl[fi][d][cls] += sgn;
                            }
                        }
                    }
                }
            }

            while (pi < pts.size() && pts[pi] == n) {
                pref[n] = cur;
                ++pi;
            }
        }
    }

    auto emit = [&](const string& tag, i64 X, int fi) {
        Pref hi = pref[X], lo = pref[X / 2];
        i64 A = hi.A - lo.A, B = hi.B - lo.B, C = hi.C - lo.C, D = hi.D - lo.D;
        i64 V = A + B + C;
        i64 W2 = A*A + B*B + C*C - A*B - B*C - C*A;
        i64 Q = 3 * (A*A + B*B + C*C);
        assert(V*V + 2*W2 == Q);
        long long vPpm = llround(1e6 * (double)(V*V) / (double)X);
        long long wPpm = llround(1e6 * (double)(2*W2) / (double)X);
        long long qPpm = llround(1e6 * (double)Q / (double)X);
        cout << tag << "," << X << "," << D << "," << A << "," << B << "," << C
             << "," << V << "," << W2 << "," << Q << "," << (Q - 3*D)
             << "," << vPpm << "," << wPpm << "," << qPpm;
        if (fi >= 0) {
            double sumQ = 0, sumV = 0, maxQ = 0;
            int over1 = 0;
            for (int d = 0; d < NCTRL; ++d) {
                i64 a = ctrl[fi][d][0], b = ctrl[fi][d][1], c = ctrl[fi][d][2];
                i64 vv = a + b + c;
                i64 qq = 3 * (a*a + b*b + c*c);
                double qr = (double)qq / (double)X;
                sumQ += qr;
                sumV += (double)(vv*vv) / (double)X;
                if (qr > maxQ) maxQ = qr;
                if (qq > X) ++over1;
            }
            cout << "," << fixed << setprecision(6) << (sumQ / NCTRL)
                 << "," << (sumV / NCTRL) << "," << maxQ << "," << over1;
        } else {
            cout << ",,,,";
        }
        cout << "\n";
    };

    cout << "tag,X,D,A,B,C,V,W2,Q,Eoff,V2_ppm,2W2_ppm,Q_ppm,randMeanQoverX,randMeanV2overX,randMaxQoverX,randExceed1_of20\n";
    for (i64 X : calXs) emit("CAL", X, -1);
    for (size_t fi = 0; fi < freshXs.size(); ++fi) emit("FRESH", freshXs[fi], (int)fi);
    return 0;
}
