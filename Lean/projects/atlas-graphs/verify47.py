import json,math
for pop,cert in zip(json.load(open("residual47.json")),json.load(open("matching47.json")),strict=True):
    w={n:z for n,z,_ in pop}
    assert len(w)==len(pop)
    cover=set(cert["cover"])
    dict_f={n:f for n,z,f in pop}
    used=set()
    for a,b in cert["pairs"]:
        g=math.gcd(a,b)
        assert a!=b and w[a]==-w[b] and a not in used and b not in used
        assert a//g in dict_f[a] and b//g in dict_f[b]
        used.update([a,b])
    assert len(cover)*2==len(used)
    seen={}
    for n,z,f in pop:
        if n in cover: continue
        for p in f:
            assert seen.setdefault(n//p,z)==z
    assert len(w)-len(used)==cert["remaining"]
    print("verified",len(w),len(cover),cert["remaining"],sum(w[n] for n in w.keys()-used))
