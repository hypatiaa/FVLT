import json, itertools, math
from pathlib import Path
from test_signed import rpc
from orbit_guard import alignment, orbit_guard

def test():
    # Exhaust a full common denominator for all possible sign alignments.
    checks = 0
    for terms in itertools.product(list(itertools.product((-1,1),range(-3,4))),repeat=3):
        expected = any(all((k*i)%12 == (6 if s<0 else 0) for s,k in terms) for i in range(12))
        assert alignment(terms)["reachable"] == expected
        checks += 1
    print("Exact alignment controls:",checks)
    fixture=json.loads(Path("occupation128.json").read_text(encoding="utf8"))
    tri=dict(Y=1,G=1,g=1,nodes=[[-1,1],[1,2],[-1,3]],edges=[[2,0,1],[2,1,2],[4,0,2]])
    quarter=dict(Y=1,G=1,g=1,nodes=[[1,0],[-1,2],[1,4]],edges=tri["edges"])
    dis=dict(Y=1,G=1,g=1,nodes=[[-1,0],[-1,0],[1,0],[1,0]],edges=[[1,0,1],[2,2,3]])
    joint=dict(operation="occupation",Y=3,G=1,g=1,gaps=[[2,5,5],[4,2,2]])
    unknown=dict(Y=1,G=1,g=1,nodes=[[1,0],[-1,0],[1,1],[-1,1]],edges=[[2,0,1],[2,2,3],[4,0,3],[4,1,2]])
    cases=[fixture,tri,quarter,dis,joint,unknown,
           dict(tri,edges=tri["edges"]*2),dict(tri,Y=True),dict(joint,gaps=[[2,1,2]]),
           dict(tri,nodes=[[-1,1],[0,2],[1,3]]),dict(tri,g=2),dict(tri,edges=[[1,0,4]]),dict(tri,edges=[]),
           dict(tri,operation="occupation"),dict(tri,Y=10**12+1),fixture]
    tools,out=rpc([("OrbitGuard",c) for c in cases])
    assert len(tools)==50 and tools[-2]["name"]=="OrbitGuard"
    assert tools==json.loads(Path("catalog.json").read_text(encoding="utf8"))
    assert all(x.get("isError") for x in out[6:-1]),str(out[6:-1])[:300]
    f,t,q,d,j,u=[x["structuredContent"] for x in out[:6]]
    assert f==out[-1]["structuredContent"]==orbit_guard(**fixture)
    a,b=f["probes"]
    assert (a["exceptionCount"],b["exceptionCount"])==(0,26)
    assert int(a["worstJoint"]["margin"])==12*268435456-11*96248
    assert int(b["worstJoint"]["margin"])==12*268435456-11*606090775
    assert b["worstJoint"]["violated"] and f["countStatus"]=="witness"
    assert t["graph"]["cycleRank"]==1 and t["allNodesPositive"]["turns"]=="1/2"
    assert q["allNodesPositive"]["turns"]=="1/4" and q["probes"][1]["turns"]=="1/4"
    assert d["graph"]["components"]==2 and d["allPairProductsPositive"]["reachable"] and not d["allNodesPositive"]["reachable"]
    assert j["jointStatus"]=="witness" and j["countStatus"]=="bounded_on_supplied_orbit"
    assert u["countStatus"]=="unresolved" and not u["allPairProductsPositive"]["reachable"]
    print("PASS: 50 tools,",len(out),"MCP calls, including 9 rejected requests and replay.")
    print("Occupation control:",a["exceptionCount"],b["exceptionCount"],b["worstJoint"])
if __name__=="__main__":
    test()
