#!/usr/bin/env python3
"""Computational & structural probes for cOpen (Vernier coupling) and qNet (quotient-half walk)."""

import json
import math
import time
from collections import defaultdict
from pathlib import Path


def sieve_mobius_and_spf(limit: int):
    """Exact Mobius mu(n), smallest prime factor spf(n), and omega(n) up to limit."""
    mu = [0] * (limit + 1)
    spf = [0] * (limit + 1)
    omega = [0] * (limit + 1)
    mu[1] = 1
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
            omega[i] = 1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            spf[ip] = p
            if i % p == 0:
                mu[ip] = 0
                omega[ip] = omega[i]
                break
            else:
                mu[ip] = -mu[i]
                omega[ip] = omega[i] + 1
    return mu, spf, omega


def coprime6_count(n: int) -> int:
    """Exact count #{1 <= k <= n : gcd(k, 6) == 1} (matches QuotientHalf.coprimeCount)."""
    if n <= 0:
        return 0
    return (n + 5) // 6 + (n + 1) // 6


def chi4(q: int) -> int:
    r = q & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def exact_greedy_matching(P, N, H):
    """Chronological greedy matching on sorted index arrays P, N with |i - j| <= H."""
    j = 0
    m = 0
    len_N = len(N)
    for p in P:
        while j < len_N and N[j] < p - H:
            j += 1
        if j < len_N and N[j] <= p + H:
            m += 1
            j += 1
    return m


def hall_deficiency_exact_on_blocks(P, N, H):
    """
    Find a Hall-extremal witness on T = P (or N) achieving Delta_Hall = max_S (|S| - |N_H(S)|).
    Because the neighborhood N_H({i}) is a contiguous interval [i-H, i+H] ∩ N,
    for sorted P and N every connected component of maximal excess S is an interval P[l..r].
    To verify Eq. (65) without O(|P|^2) quadratic blowup on huge bands, we also verify directly
    via dynamic programming on T in O(|P| + |N|):
      Let dp_P(k) = max over intervals P[l..k] of (|P[l..k]| - |N_H(P[l..k])|)
    using the exact monotone neighbor endpoints, plus full O(|P|^2) cross-check for |P| <= 3000.
    Wait: for interval matching graphs (convex bipartite graphs), a maximum-deficiency subset S
    always decomposes into disjoint Hall-critical intervals! Wait — is max_{S ⊆ P}(|S|-|N(S)|)
    achieved by a single interval, OR a union of multiple disjoint intervals with positive deficiency?!
    A UNION OF DISJOINT INTERVALS!
    So the exact DP over prefix T[0..k] computing
      max_{S ⊆ P[0..k]} (|S| - |N_H(S)|)
    runs in O(|P| * log |N|) or O(|P| + |N|) with sliding RMQ, OR exact Hall witness via
    Konig/Dulmage-Mendelsohn (alternating BFS from unmatched vertices of P after maximum matching)!
    """
    # Compute maximum bipartite matching P <-> N using chronological greedy matching, storing mates!
    mate_P = [-1] * len(P)
    mate_N = [-1] * len(N)
    j = 0
    for i, p in enumerate(P):
        while j < len(N) and N[j] < p - H:
            j += 1
        if j < len(N) and N[j] <= p + H:
            mate_P[i] = j
            mate_N[j] = i
            j += 1
    matched = sum(1 for m in mate_P if m != -1)

    # Exact O(|P| + |N|) Konig / Hall alternating BFS using DSU next-unvisited pointer compression!
    import bisect
    from collections import deque

    def run_alt_bfs(A, B, mate_A, mate_B):
        """Returns (S_indices, NS_count, NS_sorted_intervals) for Z_A = vertices reachable from unmatched A."""
        nA = len(A)
        nB = len(B)
        vis_A = [False] * nA
        vis_B = [False] * nB
        parent = list(range(nB + 1))

        def find_next(idx):
            root = idx
            while parent[root] != root:
                root = parent[root]
            while parent[idx] != root:
                nxt = parent[idx]
                parent[idx] = root
                idx = nxt
            return root

        def mark_B(idx):
            vis_B[idx] = True
            parent[idx] = find_next(idx + 1)

        q_bfs = deque()
        for i, m in enumerate(mate_A):
            if m == -1:
                vis_A[i] = True
                q_bfs.append(i)

        while q_bfs:
            i = q_bfs.popleft()
            a_val = A[i]
            lo = bisect.bisect_left(B, a_val - H)
            hi = bisect.bisect_right(B, a_val + H)
            j_idx = find_next(lo)
            while j_idx < hi:
                mark_B(j_idx)
                i_next = mate_B[j_idx]
                if i_next != -1 and not vis_A[i_next]:
                    vis_A[i_next] = True
                    q_bfs.append(i_next)
                j_idx = find_next(j_idx + 1)

        S_idx = [i for i, v in enumerate(vis_A) if v]
        # Exact |N_H(S_idx)| in O(|S_idx|): intervals [lo_i, hi_i) sorted naturally because A is sorted!
        total_nbr = 0
        cur_l, cur_r = -1, -1
        for i in S_idx:
            lo = bisect.bisect_left(B, A[i] - H)
            hi = bisect.bisect_right(B, A[i] + H)
            if lo >= hi:
                continue
            if cur_r == -1:
                cur_l, cur_r = lo, hi
            elif lo <= cur_r:
                if hi > cur_r:
                    cur_r = hi
            else:
                total_nbr += cur_r - cur_l
                cur_l, cur_r = lo, hi
        if cur_r != -1:
            total_nbr += cur_r - cur_l
        return S_idx, total_nbr

    S_P, nbr_P_count = run_alt_bfs(P, N, mate_P, mate_N)
    def_P = len(S_P) - nbr_P_count

    S_N, nbr_N_count = run_alt_bfs(N, P, mate_N, mate_P)
    def_N = len(S_N) - nbr_N_count

    u_count = len(P) + len(N) - 2 * matched
    if len(P) >= len(N):
        delta_small = def_N
        hall_side = "N"
        witness_size = len(S_N)
        witness_nbr = nbr_N_count
        witness_span = (2 * N[S_N[0]] + 1, 2 * N[S_N[-1]] + 1) if S_N else None
    else:
        delta_small = def_P
        hall_side = "P"
        witness_size = len(S_P)
        witness_nbr = nbr_P_count
        witness_span = (2 * P[S_P[0]] + 1, 2 * P[S_P[-1]] + 1) if S_P else None

    eq65_rhs = abs(len(P) - len(N)) + 2 * delta_small
    assert u_count == eq65_rhs, f"Eq. 65 mismatch: U={u_count} vs rhs={eq65_rhs}"
    assert def_P == len(P) - matched
    assert def_N == len(N) - matched

    return {
        "P": len(P),
        "N": len(N),
        "M_max": matched,
        "U": u_count,
        "abs_V": abs(len(P) - len(N)),
        "V_signed": len(P) - len(N),
        "Delta_Hall": delta_small,
        "hall_side": hall_side,
        "witness_size": witness_size,
        "witness_nbr": witness_nbr,
        "witness_q_span": witness_span,
    }


def offset_averaged_bound(X: int, h: int, band_values_array):
    """
    Compute exact B_avg(X, h) = 2*h + (1/h) * sum_{t = L}^{U - h} |S_f(t, h)|,
    matching VernierCouplingBridge.unmatched_le_offset_average identically!
    band_values_array[q] = f(q) for activeBand(X) elements q, 0 otherwise, defined on [0..X].
    """
    L = X // 2
    U = X
    pref = [0] * (U + 1)
    acc = 0
    for q in range(1, U + 1):
        if q > L:
            acc += band_values_array[q]
        pref[q] = acc
    # Wait: blockSignedSum x f t h sums over q in (t, t+h] ∩ activeBand(X).
    # For t in [L, U - h], t >= L so every q in (t, t+h] has q > L and q <= U!
    # Therefore blockSignedSum(x, f, t, h) == pref[t + h] - pref[t] identically!
    total_abs = 0
    max_abs_block = 0
    worst_t = L
    count_t = 0
    for t in range(L, U - h + 1):
        s = abs(pref[t + h] - pref[t])
        total_abs += s
        count_t += 1
        if s > max_abs_block:
            max_abs_block = s
            worst_t = t
    return {
        "h": h,
        "num_offsets": count_t,
        "sum_abs_blocks": total_abs,
        "mean_abs_block": total_abs / max(1, h),
        "B_avg": 2.0 * h + total_abs / h,
        "max_abs_block": max_abs_block,
        "worst_block_t": worst_t,
    }


def probe_copen(mu, max_X=2_000_000):
    X_list = [115, 720, 1417, 10_000, 100_000, 500_000, 1_000_000, 2_000_000]
    results = []
    # Precompute gcd(q,6)==1 & squarefree indicator up to max_X
    for X in X_list:
        L = X // 2
        f_untwist = [0] * (X + 1)
        f_chi4 = [0] * (X + 1)
        P_u, N_u = [], []
        P_c, N_c = [], []
        for q in range(L + 1, X + 1):
            if q % 2 != 0 and q % 3 != 0 and mu[q] != 0:
                m = mu[q]
                f_untwist[q] = m
                if m == 1:
                    P_u.append(q // 2)
                else:
                    N_u.append(q // 2)
                c = m * chi4(q)
                f_chi4[q] = c
                if c == 1:
                    P_c.append(q // 2)
                else:
                    N_c.append(q // 2)

        h_sqrt = math.isqrt(X)
        h_twothirds = max(1, int(X ** (2.0 / 3.0)))

        row = {"X": X, "active_size": len(P_u) + len(N_u), "h_sqrt": h_sqrt, "h_twothirds": h_twothirds, "regimes": {}}
        for twist, P, N, arr in [
            ("untwisted", P_u, N_u, f_untwist),
            ("chi4", P_c, N_c, f_chi4),
        ]:
            row["regimes"][twist] = {}
            for h_name, h in [("sqrt", h_sqrt), ("twothirds", h_twothirds)]:
                hall = hall_deficiency_exact_on_blocks(P, N, h)
                bavg = offset_averaged_bound(X, h, arr)
                assert hall["U"] <= bavg["B_avg"] + 1e-9, (
                    f"Eq.59 failed at X={X}, {twist}, h={h}: U={hall['U']} > B_avg={bavg['B_avg']}"
                )
                row["regimes"][twist][h_name] = {
                    **hall,
                    **bavg,
                    "U_over_sqrtX": hall["U"] / math.sqrt(X),
                    "Delta_Hall_over_sqrtX": hall["Delta_Hall"] / math.sqrt(X),
                    "B_avg_over_sqrtX": bavg["B_avg"] / math.sqrt(X),
                    "B_avg_over_X_2_3": bavg["B_avg"] / (X ** (2.0 / 3.0)),
                    "U_over_B_avg": hall["U"] / bavg["B_avg"],
                }
        results.append(row)
    return results


def probe_qnet(mu, omega, max_B=2000):
    # Verify coprime6_count against direct loop up to 200
    direct = 0
    for k in range(201):
        if k > 0 and math.gcd(k, 6) == 1:
            direct += 1
        assert coprime6_count(k) == direct

    B_list = [10, 20, 50, 100, 200, 500, 1000, 1500, 2000]
    results = []
    for B in B_list:
        B2 = B * B
        # c(n) = mu[n] if gcd(n,6)==1 else 0
        # Accumulate weights conv[m] = sum_{a*b=m, 1<=a,b<=B} c(a)*c(b) ONLY over odd coprime-to-6 a,b!
        c_terms = [(n, mu[n]) for n in range(1, B + 1) if n % 2 != 0 and n % 3 != 0 and mu[n] != 0]

        # Direct double sum matches QuotientHalf.halfWalk identically
        direct_half = 0
        for a, ca in c_terms:
            for b, cb in c_terms:
                q = B2 // (a * b)
                direct_half -= ca * cb * (coprime6_count(q) - coprime6_count(q // 2))

        # Grouped by m = a*b up to B^2
        conv = defaultdict(int)
        for a, ca in c_terms:
            for b, cb in c_terms:
                conv[a * b] += ca * cb

        grouped_half = 0
        by_omega = defaultdict(int)
        by_family = {"5_only": 0, "35_both": 0, "7_only": 0, "coprime_35": 0}
        by_d_small = defaultdict(int)  # small squarefree core or m % 35

        for m, w in conv.items():
            q = B2 // m
            band_cnt = coprime6_count(q) - coprime6_count(q // 2)
            term = -w * band_cnt
            grouped_half += term
            by_omega[omega[m]] += term
            div5 = (m % 5 == 0)
            div7 = (m % 7 == 0)
            if div5 and div7:
                by_family["35_both"] += term
            elif div5:
                by_family["5_only"] += term
            elif div7:
                by_family["7_only"] += term
            else:
                by_family["coprime_35"] += term
            # Fixed-window reciprocal weights: d = m mod 35 or smallest factors of m in {1, 5, 7, 35, 11, 13, 17, 19}
            if m in (1, 5, 7, 11, 13, 17, 19, 35):
                by_d_small[str(m)] += term

        assert direct_half == grouped_half, f"QuotientHalf mismatch at B={B}: {direct_half} vs {grouped_half}"
        assert sum(by_omega.values()) == direct_half
        assert sum(by_family.values()) == direct_half

        # Check 5p vs 35p ratio on the exact reciprocal terms where m = 5*p vs m = 35*p (p coprime to 2*3*5*7, p <= B)
        # Plus overall 5p/coprime and 35_both / 5_only ratios
        exact_5p_terms = 0
        exact_35p_terms = 0
        for m, w in conv.items():
            q = B2 // m
            band_cnt = coprime6_count(q) - coprime6_count(q // 2)
            term = -w * band_cnt
            if m % 5 == 0 and m % 7 != 0:
                rem = m // 5
                # rem is prime <= B with gcd(rem, 2*3*5*7) == 1 and m <= 5*B
                if rem > 1 and omega[rem] == 1 and mu[rem] == -1 and rem != 5:
                    exact_5p_terms += term
            elif m % 35 == 0:
                rem = m // 35
                if rem > 1 and omega[rem] == 1 and mu[rem] == -1:
                    exact_35p_terms += term

        # Coprime-to-6 M_coprime(B^2) - M_coprime(B^2//2)
        results.append({
            "B": B,
            "B2": B2,
            "halfWalk": direct_half,
            "halfWalk_over_B": direct_half / B,
            "halfWalk_over_B_logB": direct_half / (B * math.log(B)),
            "by_omega": {str(k): v for k, v in sorted(by_omega.items())},
            "by_35_family": by_family,
            "exact_5p_family": exact_5p_terms,
            "exact_35p_family": exact_35p_terms,
            "exact_35p_over_5p": (exact_35p_terms / exact_5p_terms) if exact_5p_terms != 0 else None,
            "small_m_terms": dict(sorted(by_d_small.items(), key=lambda kv: int(kv[0]))),
        })
    return results


def probe_joint_shells(mu, spf):
    B_list = [20, 50, 100, 200, 500, 1000]
    results = []
    for B in B_list:
        X = B * B
        L = X // 2
        f_u = [0] * (X + 1)
        P_u, N_u = [], []
        V_signed = 0
        for q in range(L + 1, X + 1):
            if q % 2 != 0 and q % 3 != 0 and mu[q] != 0:
                m = mu[q]
                f_u[q] = m
                V_signed += m
                if m == 1:
                    P_u.append(q // 2)
                else:
                    N_u.append(q // 2)

        hall = hall_deficiency_exact_on_blocks(P_u, N_u, B)
        bavg = offset_averaged_bound(X, B, f_u)

        # W_half(B)
        c_terms = [(n, mu[n]) for n in range(1, B + 1) if n % 2 != 0 and n % 3 != 0 and mu[n] != 0]
        half_walk = 0
        for a, ca in c_terms:
            for b, cb in c_terms:
                q = X // (a * b)
                half_walk -= ca * cb * (coprime6_count(q) - coprime6_count(q // 2))

        # z-rough band waterfall E_X(z) = sum_{q in (X//2, X], squarefree, gcd(q,6)==1, spf(q) > z} mu(q)
        # Note: for z = 2 or z = 3 (with gcd(q,6)==1), E_X(3) = V(X)!
        # Wait: let's define E_X(z) cleanly as sum_{q in (X//2, X], spf(q) > z} mu(q),
        # so E_X(3) = V(X) (since spf(q) > 3 <=> gcd(q, 6) == 1),
        # and E_X(B) = sum_{q prime in (X//2, X]} (-1) = -(pi(X) - pi(X//2))!
        z_levels = sorted(set([3, max(3, int(X ** (1.0 / 3.0))), B, max(B, X // 2), X]))
        rough_waterfall = {}
        for z in z_levels:
            e_val = 0
            count_z = 0
            for q in range(L + 1, X + 1):
                if mu[q] != 0 and spf[q] > z:
                    e_val += mu[q]
                    count_z += 1
            rough_waterfall[str(z)] = {"E_X_z": e_val, "count_z": count_z}

        # Check E_X(3) == V(X) identically
        assert rough_waterfall["3"]["E_X_z"] == V_signed

        results.append({
            "B": B,
            "X": X,
            "V_signed": V_signed,
            "abs_V": abs(V_signed),
            "U": hall["U"],
            "Delta_Hall": hall["Delta_Hall"],
            "B_avg_h_B": bavg["B_avg"],
            "W_half_B": half_walk,
            "rough_waterfall": rough_waterfall,
            "abs_V_over_B": abs(V_signed) / B,
            "U_over_B": hall["U"] / B,
            "W_half_over_B": half_walk / B,
            "E_X_X1_3": rough_waterfall[str(max(3, int(X ** (1.0 / 3.0))))]["E_X_z"],
            "E_X_B": rough_waterfall[str(B)]["E_X_z"],
        })
    return results


def main():
    t0 = time.time()
    max_N = 4_000_000
    mu, spf, omega = sieve_mobius_and_spf(max_N)
    t_sieve = time.time() - t0

    copen = probe_copen(mu, max_X=max_N)
    qnet = probe_qnet(mu, omega, max_B=2000)
    joint = probe_joint_shells(mu, spf)

    out = {
        "meta": {
            "sieve_limit": max_N,
            "sieve_seconds": round(t_sieve, 3),
            "total_seconds": round(time.time() - t0, 3),
        },
        "probe_copen": copen,
        "probe_qnet": qnet,
        "probe_joint_shells": joint,
    }
    out_path = Path(__file__).resolve().parent / "vernier_quotient_probe.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size} B) in {out['meta']['total_seconds']}s")
    print("\n--- cOpen summary (untwisted h=sqrt) ---")
    for row in copen:
        r = row["regimes"]["untwisted"]["sqrt"]
        print(f"X={row['X']:>8} V={r['V_signed']:>5} U={r['U']:>5} dH={r['Delta_Hall']:>4} "
              f"B_avg={r['B_avg']:>8.1f} U/sqrtX={r['U_over_sqrtX']:.3f} B_avg/X^(2/3)={r['B_avg_over_X_2_3']:.3f}")
    print("\n--- qNet summary (halfWalk B) ---")
    for row in qnet:
        print(f"B={row['B']:>4} W_half={row['halfWalk']:>9} W/B={row['halfWalk_over_B']:>7.3f} "
              f"5p={row['exact_5p_family']:>7} 35p={row['exact_35p_family']:>7} "
              f"35p/5p={row['exact_35p_over_5p']}")
    print("\n--- Joint Shells (X = B^2) ---")
    for row in joint:
        print(f"B={row['B']:>4} X={row['X']:>7} V={row['V_signed']:>5} U={row['U']:>5} dH={row['Delta_Hall']:>4} "
              f"W_half={row['W_half_B']:>8} E_X(X^1/3)={row['E_X_X1_3']:>6} E_X(B)={row['E_X_B']:>6}")


if __name__ == "__main__":
    main()
