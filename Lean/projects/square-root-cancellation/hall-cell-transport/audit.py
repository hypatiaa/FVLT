"""Reconcile the flow/cover ledgers, prefix jumps, and whole-window envelope."""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
X_VALUES = {4_500_000, 5_001_000, 6_494_029, 50_000_000, 73_291_943, 73_791_943,
            74_291_943, 100_000_000, 170_000_000, 259_573_633, 350_000_000, 500_000_000}
MAIN_FIELDS = ("width", "groups", "group_edges", "P", "N", "matched", "d_plus", "d_minus",
               "cross_cells", "cross_ranks", "selected_positive", "reached_negative")
LEDGER_FIELDS = ("signed_same_cell_total", "new_neighbors", "deficit", "positive_local_total",
                 "active_cells", "mask_changes")
POTENTIAL_FIELDS = ("positive_jumps", "negative_jumps", "switches_with_shortfall", "largest_shortfall",
                    "cell_at_largest_shortfall", "jump_at_largest_shortfall", "local_cost_at_largest_shortfall")


def read_receipt(name):
    path = HERE / f"NUCLEUS-{name}.tsv"
    raw = path.read_bytes()
    received = sha256(raw).hexdigest()
    assert sha256((HERE/"cell_transport.cpp").read_bytes()).hexdigest().encode() in raw
    bands, results, envelopes = {}, defaultdict(lambda: defaultdict(dict)), []
    for line in raw.decode().splitlines():
        row = line.split()
        kind = row[0]
        if kind == "cell":
            x, split = map(int,row[1:3])
            results[x][split].update(dict(zip(MAIN_FIELDS,map(int,row[3:]),strict=True)))
        elif kind == "ledger":
            x, split, orientation = int(row[1]), int(row[2]), row[3]
            results[x][split][orientation] = dict(zip(LEDGER_FIELDS,map(int,row[4:]),strict=True))
        elif kind == "potential":
            x, orientation = int(row[1]), row[2]
            results[x][-2][orientation]["potential"] = dict(zip(POTENTIAL_FIELDS,map(int,row[3:]),strict=True))
        elif kind == "rank":
            x, split, rank, demand, supply, plus, minus = map(int,row[1:])
            results[x][split].setdefault("rank_rows",[]).append([rank,demand,supply,plus,minus])
        elif kind == "band":
            x, v, b, radius = map(int,row[1:])
            bands[x] = {"V": v, "B": b, "scaled_radius_floor": radius}
        elif kind == "envelope":
            envelopes.append(tuple(map(int,row[1:])))

    for x, modes in results.items():
        for mode, cell in modes.items():
            assert cell["P"] - cell["matched"] == cell["d_plus"]
            assert cell["N"] - cell["matched"] == cell["d_minus"]
            assert cell["selected_positive"] - cell["reached_negative"] == cell["d_plus"]
            rho = isqrt(1151**2*x*65536**2)//1000
            assert cell["width"] == rho//max(1,abs(mode))
            if x in bands:
                band = bands[x]
                assert band["scaled_radius_floor"] == rho
                assert 2*(cell["P"]-cell["N"]) + band["B"] == band["V"]
            expected = (cell["selected_positive"],cell["reached_negative"],cell["d_plus"],cell["d_minus"])
            assert tuple(sum(r[i] for r in cell["rank_rows"]) for i in range(1,5)) == expected
            cell["K"] = max(cell["d_plus"],cell["d_minus"])
            for orientation, d in (("forward",cell["d_plus"]),("reverse",cell["d_minus"])):
                account = cell[orientation]
                assert account["signed_same_cell_total"]-account["new_neighbors"] == account["deficit"] == d
                if mode == -2:
                    p = account["potential"]
                    assert p["positive_jumps"]+p["negative_jumps"] == account["signed_same_cell_total"]
                    assert p["jump_at_largest_shortfall"]-p["local_cost_at_largest_shortfall"] == p["largest_shortfall"]
    return results,bands,envelopes,received


prior = {}
for directory,names in (
    ("hall-regional-charge",["NUCLEUS-window.tsv","NUCLEUS-tight.tsv","NUCLEUS-large.tsv"]),
    ("hall-reverse-peak",["NUCLEUS_REVERSE.tsv"]),
):
    for name in names:
        for line in (ROOT/directory/name).read_text().splitlines():
            if line.startswith("point "):
                x,p,n,m,plus,minus,v,b = map(int,line.split()[1:])
                prior[x] = (p,n,m,max(plus,minus),v)
for path in (ROOT/"hall-reverse-peak/scout-profiles").glob("*.profile.tsv"):
    row = next(line.split() for line in path.read_text().splitlines() if line.startswith("point "))
    x,p,n,_,m = map(int,row[1:6])
    prior.setdefault(x,(p,n,m,max(p,n)-m,None))

points,bands,_,point_hash = read_receipt("ledger")
assert set(points) == set(bands) == X_VALUES
for x,b in sorted(bands.items()):
    block,adjacent = points[x][0],points[x][-2]
    assert adjacent["K"] <= isqrt(x) < block["K"]
    if x in prior:
        p,n,m,k,v = prior[x]
        assert (adjacent["P"],adjacent["N"]) == (p,n) and adjacent["matched"] <= m
        assert v is None or v == b["V"]
        b["previous_exact_K"] = k
    print(x, isqrt(x), block["K"], adjacent["K"], b.get("previous_exact_K"))

common,_,envelopes,window_hash = read_receipt("window")
assert len(envelopes) == 41 and len(common) == 41
limits=[]
for left,right,p,n in envelopes:
    row=common[left][-2]
    assert row["P"] <= p and row["N"] <= n
    k=max(p,n)-row["matched"]
    assert k*k <= left
    limits.append({"first":left,"last":right,"cap":k,"guaranteed_matching":row["matched"]})
assert limits[0]["first"] == 73_291_943 and limits[-1]["last"] == 74_291_943
assert all(l["last"]+1==r["first"] for l,r in zip(limits,limits[1:]))
maximum=max(limits,key=lambda b:Fraction(b["cap"]**2,b["first"]))
print("window",sum(b["last"]-b["first"]+1 for b in limits),"worst",maximum)

result={"native_receipts":{"NUCLEUS-ledger.tsv":point_hash,"NUCLEUS-window.tsv":window_hash},
        "points":{x:{"band":bands[x],"isolated_cells":points[x][0],"adjacent_cells":points[x][-2]}
                  for x in sorted(X_VALUES)},"window_bounds":limits,"worst_window_block":maximum}
(HERE/"CELL_AUDIT.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8", newline=chr(10))
