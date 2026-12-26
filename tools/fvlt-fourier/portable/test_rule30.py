"""Recompute the pen from a single seed, independently of the stored table."""
from itertools import product
from math import comb
from rule30 import read, SCAN, MODULI


def verify():
    x, words, centers = 1, [], []
    for a in range(131072 + 6):
        words.append((x << 15 >> a) & (2**31 - 1))
        centers.append(words[-1] >> 15 & 1)
        x = (x << 2) ^ (x | (x << 1))
    checked = 0
    for t in range(1, 16):
        cones = [(x >> (15-t)) & (2**(2*t+1)-1) for x in words[:32768]]
        for k in range(1, t+1):
            if comb(t, k) % 2 == 0:
                continue
            stencil = [2*k, *range(2*k-1, 0, -2)]
            mask = sum(1 << i for i in stencil)
            corners = {sum(v << j for v,j in zip(bits, stencil)): "".join(map(str,bits))
                       for rev in product((0,1), repeat=len(stencil)) for bits in [rev[::-1]]}
            for p in MODULI:
                groups = {}
                for a, w in enumerate(cones):
                    groups.setdefault((w & ~mask, a % p), {}).setdefault(w & mask, a)
                count = 0
                for g in groups.values():
                    if len(g) == len(corners):
                        assert sum(centers[a+t] for a in g.values()) % 2 == 1
                        count += 1
                w,r = max(groups, key=lambda key:len(groups[key]))
                g = groups[w,r]
                result = read(t=t,k=k,modulus=p)
                assert (result["groups"], result["complete"], result["best_coverage"]) == (len(groups),count,len(g))
                assert result["residue"] == r and result["stencil"] == stencil
                assert result["background"] == "".join("*" if i in stencil else str(w >> i & 1) for i in range(2*t+1))
                rows = sorted(g,key=lambda key:corners[key][::-1])[:32]
                assert result["example"] == [dict(corner=corners[i],age=g[i],color=centers[g[i]+t]) for i in rows]
                checked += 1
                if (t,k,p) == (6,2,1):
                    missing = [(key,g) for (key,_),g in groups.items() if len(g)==7 and mask not in g]
                    cases = read(operation="completions")["cases"]
                    assert len(cases)==len(missing)==11 and count==881
                    for (key,g),case in zip(missing,cases):
                        ages = [g[i] for i in corners if i != mask]
                        assert case["ages"]==ages and case["background"]==key
                        assert case["colors"]==[centers[a+t] for a in ages]
                        a = next(i for i in range(32768,131072) if (words[i] >> 9 & 8191) == (key | mask))
                        assert case["first_111_age"]==a and centers[a+t]==case["observed"]==case["predicted"]
                    assert "".join(str(c["observed"]) for c in cases)=="01010101000"
    assert checked == len(SCAN) == 325 and read()["complete"]==1
    print("PASS 325 scans and 11 first completions")


if __name__ == "__main__":
    verify()
