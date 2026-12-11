"""Check the per-side window certificates and the moving-cut ledger."""

import json
import runpy
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "hall-cluster-census"
WINDOWS = [(4499936,4500064),(5000936,5001064),(49999488,50000512)]
RANK_EDGES = {(4,2),(4,6),(8,6),(8,10),(10,8)}


def slot_windows(path):
    slots = {}
    for line in path.read_text().splitlines():
        if not line.startswith("slot "):
            continue
        x,p,n,m0,m1,k0,k1,b = map(int,line.split()[1:])
        assert x not in slots and 0 <= m0 <= m1 <= min(p,n)
        assert 0 <= k0 == max(p,n)-m1 <= k1 == max(p,n)-m0
        assert 2*(p+n-2*m1)+b > isqrt(x)
        assert k1 <= isqrt(x) and m1-m0 <= 2
        slots[x] = dict(x=x,positive=p,negative=n,matched_lo=m0,matched_hi=m1,
                        k_lo=k0,k_hi=k1,boundary_abs=b)
    assert set(slots) == {x for a,b in WINDOWS for x in range(a,b+1)}
    points = json.loads((PRIOR/"CENSUS.json").read_text())["fresh"]
    assert len(points)==40
    for point in points:
        raw = point["same_cut"]
        d = max(raw["defect"],raw["reverse_defect"])
        assert d <= isqrt(point["x"])
        if (s := slots.get(point["x"])) is not None:
            assert s["k_lo"] <= d <= s["k_hi"]
    best_high = max(Fraction(s["k_hi"],isqrt(x)) for x,s in slots.items())
    argmax = min(x for x,s in slots.items() if Fraction(s["k_lo"],isqrt(x)) == best_high)
    assert (best_high,argmax)==(Fraction(704,2236),5001023)
    summaries = []
    for a,b in WINDOWS:
        group = [slots[x] for x in range(a,b+1)]
        summaries.append(dict(first=a,last=b,known_exact=sum(s["k_lo"]==s["k_hi"] for s in group),
                              max_lo=max(s["k_lo"] for s in group), max_hi=max(s["k_hi"] for s in group)))
    return dict(window_summaries=summaries, slots=list(slots.values()),
                max_ratio_cutoff=argmax, max_ratio_numerator=slots[argmax]["k_hi"],
                max_ratio_denominator=isqrt(argmax), original_point_checkpoints=len(points))


def near_twice(x,a,b):
    a,b=sorted((a,b))
    den,num=1000000,4*x*1151**2
    excess=max(0,(b-a)*den-num)
    return excess**2 <= 4*a*den*num


def geometry_bound():
    spans=defaultdict(lambda: defaultdict(list))
    target_ranks=defaultdict(set)
    for line in (HERE/"OLD-CUTS.tsv").read_text().splitlines():
        kind, x, *data = line.split()
        x=int(x)
        if kind=="component":
            rank,a,b,c,d,_=map(int,data)
            spans[x][rank].append((a*b,c*d))
        elif kind=="rank" and int(data[2]):
            target_ranks[x].add(int(data[0]))
    output={}
    for x,groups in spans.items():
        components={}
        for n in sorted(target_ranks[x]):
            last=0
            count=0
            for a,b in sorted(s for p,rows in groups.items() if p == n or (p,n) in RANK_EDGES
                              for s in rows):
                if last==0 or (a>last and not near_twice(x,a,last)):
                    count+=1
                last=max(last,b)
            components[n]=count
        points_per_side=isqrt(99**2*x//6000**2)+1
        output[x]=dict(compatible_components=components,
                       points_per_side=points_per_side,
                       gain_upper=2*sum(components.values())*points_per_side)
    return output


def moving_cuts(path):
    previous=runpy.run_path(str(PRIOR/"audit.py"))
    census, joints, clusters = {}, {}, defaultdict(list)
    done = set()
    movement, by_rank = {}, defaultdict(list)
    for line in path.read_text().splitlines():
        if line.startswith(("point ", "joint ", "cluster ")):
            kind,*values=line.split()
            row=dict(zip(previous[kind.upper()],map(int,values),strict=True))
            if kind=="point":
                census[row["x"]]=row
            elif kind=="joint":
                joints[row["x"]]=row
            else:
                clusters[row["x"]].append(row)
        elif line.startswith("moving_done "):
            done.add(int(line.split()[1]))
        elif line.startswith("movement "):
            x,pa,pb,ao,aw,bo,bw,ko,kw=map(int,line.split()[1:])
            movement[x]=dict(x=x,old_demand=pa,new_demand=pb,old_at_old=ao,old_at_wide=aw,
                             new_at_old=bo,new_at_wide=bw,k_old=ko,k_wide=kw)
        elif line.startswith("movement_rank "):
            fields=("x","rank","demand_both","demand_old_only","demand_new_only",
                    "supply_both_wide","supply_old_only_wide","supply_new_only_wide","frozen_supply_gain")
            row=dict(zip(fields,map(int,line.split()[1:]),strict=True))
            by_rank[row["x"]].append(row)
    geometry=geometry_bound()
    assert set(census)==set(joints)==set(movement)==set(geometry)==done
    for x,r in movement.items():
        pa,pb = r["old_demand"],r["new_demand"]
        ao,aw,bo,bw = (r[n] for n in ("old_at_old","old_at_wide","new_at_old","new_at_wide"))
        p,j,cores = census[x],joints[x],clusters[x]
        rows = by_rank[x]
        sums = lambda key: sum(row[key] for row in rows)
        assert ao >= bo and bw >= aw and ao >= aw and bo >= bw
        assert pa == sums("demand_both")+sums("demand_old_only")
        assert pb == sums("demand_both")+sums("demand_new_only")
        assert pa-aw == sums("supply_both_wide")+sums("supply_old_only_wide")
        assert pb-bw == sums("supply_both_wide")+sums("supply_new_only_wide")
        assert ao-aw == sums("frozen_supply_gain")
        assert bw == j["defect"] == p["positives"]-p["matched"]
        assert r["k_old"] == ao+max(0,p["negatives"]-p["positives"])
        assert r["k_wide"] == bw+max(0,p["negatives"]-p["positives"])
        premium = bw-aw
        gain_difference=ao-aw-(bo-bw)
        assert premium == gain_difference-(ao-bo)
        assert 0 <= premium <= gain_difference <= ao-aw <= geometry[x]["gain_upper"]
        assert j["cluster_joint"]+j["outside_charge"]==bw
        r.update(frozen_gain=ao-aw,new_gain=bo-bw,premium=premium,
                 low_interior=sum(c["low_demand"]-c["low_supply"] for c in cores),
                 high_interior=sum(c["high_demand"]-c["high_fresh"] for c in cores),
                 joint=j,cores=cores,by_rank=rows,geometry_bound=geometry[x])
    return list(movement.values())


def main():
    window_path=HERE/"NUCLEUS-window_slots.tsv"
    moving_path=HERE/"NUCLEUS-moving.tsv"
    result=dict(
        per_side_windows=slot_windows(window_path),moving=moving_cuts(moving_path),
        sha256={p.name:sha256(p.read_bytes()).hexdigest()
                for p in (window_path,moving_path,HERE/"OLD-CUTS.tsv")},
    )
    (HERE/"MOVING-CUT-AUDIT.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
    for r in result["moving"]:
        print(r["x"],r["old_at_wide"],r["new_at_wide"],r["premium"],r["k_wide"],
              r["geometry_bound"],r["low_interior"],r["high_interior"],r["joint"]["outside_charge"])


if __name__=="__main__":
    main()
