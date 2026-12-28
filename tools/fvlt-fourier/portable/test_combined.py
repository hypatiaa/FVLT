import math, json, itertools
from pathlib import Path
from test_signed import rpc
from combined_instrument import NAME, instrument, sieve
def close(x,y):
    assert math.isclose(x,y,rel_tol=1e-10,abs_tol=1e-9),(x,y)
def test():
    valid=[dict(s=s,t2=t) for t in (5,7) for s in (.5,1.5,2,4)]
    valid.extend([dict(weightMode='explicit',weights=[1,-2,1]),dict(weightMode='mobius'),
        dict(weightMode='mertens',N=30),dict(weightMode='explicit',weights=[1,2,3],betaIndex=60,s=1),
        dict(operation='oracle',Q=8,N=30,a=3,k=5),dict(operation='oracle',Q=21,N=30,a=5,k=7),
        dict(Q=64,t1=-8,t2=-32,s=.125,rho=.2,betaIndex=239,pens='both'),
        dict(Q=1,t1=0,t2=0,rho=5,s=2,pens='0'),dict(Q=6,t1=0,t2=1,s=.3,betaIndex=7,pens='-1')])
    bad=[dict(Q=0),dict(Q=True),dict(t1=9),dict(t2=-33),dict(betaIndex=240),dict(pens='one'),
        dict(rho=.199),dict(rho=6),dict(s=13),dict(s=-1),dict(s=1e-15),dict(weightMode='explicit'),
        dict(weights=[1,2,3]),dict(weightMode='explicit',weights=[1,2]),dict(weightMode='mertens',N=4),
        dict(N=100001),dict(indices=[1,2,3]),dict(weightMode='mobius',indices=[1,2,0]),
        dict(operation='oracle',Q=6),dict(operation='oracle',Q=8,a=2),dict(operation='oracle',s=.5),
        dict(operation='oracle',k=31),dict(unknown=True)]
    tools,out=rpc([(NAME,c) for c in valid+bad+[{}]])
    assert len(tools)==50 and tools[-1]['name']==NAME
    assert tools==json.loads(Path('catalog.json').read_bytes())
    assert all(o.get('isError') for o in out[len(valid):-1])
    assert not out[-1].get('isError')
    v=[o['structuredContent'] for o in out[:len(valid)]]
    assert v[0]['viewerQuery']=='?instrument=50&Q=6&t1=1&t2=5&rho=1&betaIndex=0&pens=odd&s=0.5#energyProduct'
    for i in range(4):
        for name in ('product','defect'):close(v[i][name],v[i+4][name])
        close(v[i]['primary']['energy'],v[i+4]['reflected']['energy'])
        close(v[i]['product'],[4-2*math.sqrt(3),1,16,0][i])
        assert v[i]['exact24']['defect']['zero']==(i!=2)
    close(v[1]['primary']['energy'],3-2*math.sqrt(2))
    assert v[8]['patterns']['oddHalf']['identity'] and v[8]['exact24']['defect']['zero']
    for x,k,w in [(v[9],-4,[-1,1,-1]),(v[10],8,[-1,-2,-1])]:
        assert [r['weight'] for r in x['mapping']]==w and x['viewerQuery'] is None
        assert x['exact24']['defect']['sqrt3']==str(k) and x['exact24']['defect']['rational']=='0'
        close(x['defect'],k*math.sqrt(3))
    assert abs(v[11]['primary']['energy']-v[11]['reflected']['energy'])>1
    for x in v[12:14]:
        q=x['Q']
        M=sieve(30)[1]
        assert x['totalNumerator']==-sum(M[30//j]*(x['a']*j%q) for j in range(1,31))
        assert sum(x['sectorNumerators'].values())==x['totalNumerator']
    for x in v:
        if x['operation']=='oracle':continue
        for s in ('primary','reflected','doubled'):
            u=x[s]
            close(u['reconstructionResidual'],0)
            for b in u['branches']:
                for k in ('hopf','clifford','circle'):close(sum(z*z for z in b[k]),1)
    count=0
    for w in itertools.product(range(-2,3),repeat=3):
        for tick in (0,.5,1,1.5,2,4):
            x=instrument(weightMode='explicit',weights=list(w),s=tick)
            e=x['exact24']['defect']
            z=sum(int(a)*math.cos(i*math.pi/12) for i,a in enumerate(e['powerBasis']))
            close(z,x['defect'])
            if x['patterns']['oddHalf' if tick%1 else 'integer']['identity']:assert e['zero']
            count+=1
    print('PASS real stdio',len(valid),'valid',len(bad),'invalid + recovery;',count,'exact/numeric controls')
    print('Q6 products',*[round(x['product'],8) for x in v[:4]],'sqrt3 coefficients',*[x['exact24']['defect']['sqrt3'] for x in v[9:11]])
if __name__=='__main__':test()
