"""Run from the unpacked candidate. No network, solver or profile required."""
import math,json
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
from test_signed import rpc

M,A,B='MultiscaleSignedEnergy','ArithmeticInteractionSpectrum','ProofBudget'
def run(cases):
    tools,replies=rpc(cases)
    assert len(tools)==50 and tools[:45]==json.loads(Path('catalog.json').read_text(encoding='utf8'))[:45]
    for item in replies:
        assert not item.get('isError'),str(item)[:240]
    return [item['structuredContent'] for item in replies]

def mu(e):
    if math.gcd(e,6)>1:return 0
    i=2
    sign=1
    while i*i<=e:
        if e%(i*i)==0:return 0
        if e%i==0:
            e//=i
            sign=-sign
        i+=1
    return -sign if e>1 else sign

def direct(x,row=None):
    h=math.isqrt(3*x)
    g=defaultdict(list)
    for d in range(1,h+1):
        if row and d!=row:continue
        for e in range(d+1,h+1):
            n=6*x//(d*e)
            if d*e>h and n<e and mu(d)*mu(e):
                g[d,n].append(mu(e))
    return sum(n*sum(v)**2 for (_,n),v in g.items()),sum(n*len(v) for (_,n),v in g.items())

args=[dict(x=x) for x in range(1,101)]+[dict(x=10000,row=5,detail=True),dict(x=500,detail=True)]
clocks=run([(M,dict(operation='windcap',**a)) for a in args])
for a,c in zip(args,clocks):
    assert (c['energy'],c['diagonal'])==direct(a['x'],a.get('row'))
    assert c['transfer']['transferBound']>=c['energy']
assert any(p['n']>72 for p in clocks[-2]['packets'])
print('102 WindCap direct checks passed, including n>72')
policies=['mobius','positive','alternating','zero','ones']
bands=run([(M,dict(operation='band',Y=4096,policy=p)) for p in policies])
for p,b in zip(policies,bands):
    v=[dict(mobius=mu(e),positive=abs(mu(e)),alternating=(-1)**e,zero=0,ones=1)[p] for e in range(4096,8192)]
    for level in b['levels']:
        w=level['width']
        assert level['energy']==sum(sum(v[j:j+w])**2 for j in range(0,len(v),w))
    print(p,'Y=4096 energies w=4,8,16',*[a['energy'] for a in b['levels'] if a['width'] in (4,8,16)])
v=['1/2',-2,0,3,1]
s,=run([(M,dict(values=v,start=3,intervals=[[3,8,2],[4,8,5],[4,7,3]],detail=True,
    labels=[dict(conductor=i,occupation=[i]) for i in [1,2,1,3,3]]))])
assert s['energy']=='25/4' and s['transfer']['maxMultiplicity']==2
assert F(s['transfer']['energy'])==F(25,2)+20+3
for t in s['nodes']:
    assert F(t['parentEnergy'])==F(t['childrenEnergy'])+F(t['cross'])
a,b,c,d=run([(A,dict(records=s['records'],groupBy=['occupation','conductor'],normalization='diagonal')),
    (A,dict(records=[dict(value=2,members=['u','v']),dict(value=-1,members=['v'])],memberships=True)),
    (A,dict(records=clocks[-1]['records'],groupBy=['rank','exchange'])),
    (A,dict(records=clocks[-2]['records'],groupBy=['sign']))])
assert a['energy']=='25/4' and a['normalizedEnergy']=='25/57'
assert a['positiveCross']==4 and a['negativeCross']==-18
assert b['energy']==1 and b['overlappingRecords']==1 and b['matrix']==[[1,0],[0,0]]
assert c['energy']==clocks[-1]['energy'] and d['energy']==clocks[-2]['energy']
print('Exact intervals, packet matrices, split memberships and normalizations passed')
def node(id,**kw):
    return dict(id=id,uniform='yes',standing='verified',evidence='finite-check',**kw)
def trial(*nodes):
    return B,dict(target='goal',nodes=list(nodes))
base=node('base',power='1/4',cost=2)
goal=node('goal',op='transfer',deps=['base'],power='1/4',log=1,cost='3/2')
params=dict(parameters={},constraints=['p7_10'])
good,cyc,unknown,missing,cond,diag,eq,aggr,scalar,old=run([
    trial(base,goal),trial(goal,node('base',op='transfer',deps=['goal'])),
    trial(dict(id='goal',standing='verified',uniform='yes')),trial(goal),
    trial(node('goal',assumptions=['principal-window','RH'])),
    trial(dict(node('goal'),standing='diagnostic')),
    trial(goal,node('base',equivalentTo='goal')),
    trial(base,node('b',op='multiply',deps=['base','base']),node('goal',op='sum',deps=['base','b'])),
    (B,dict(operation='scalar',**params)),('ScaleBudgetProbe',params)])
assert good['standing']=='verified' and [good['result'][k] for k in ('power','log','cost')]==['1/2',1,3]
assert cyc['cycles'] and not cyc['result'] and unknown['standing']=='unknown' and missing['missing']==['base']
assert cond['standing']==eq['standing']=='conditional' and diag['standing']=='diagnostic'
assert aggr['result']['cost']==6 and aggr['result']['power']=='1/2'
assert scalar==old
print('DAG transfers, missing evidence, cycles, dependencies, equivalent inputs and scalar parity passed')
_,bad=rpc([(M,dict(values=[0.1])),(M,dict(values=[1]*4097)),(M,dict(operation='windcap',x=10**8)),
           (A,dict(records=[dict(value=1,weight=k,labels={'a':1}) for k in [1,2]],groupBy=['a'])),
           (B,{'private-marker':1}),(B,dict(operation='scalar',parameters={'private-marker':2}))])
assert all(i.get('isError') and 'private-marker' not in str(i) for i in bad)
print('6 rejection controls passed')
v,=run([('VernierCrossSpectrum',dict(x=1418,w=2,detail='blocks',limit=40))])
args=dict(operation='vernier',detail=v['detail'],conductors=v['conductors'])
r,=run([(A,args)])
assert r['energy']==int(v['R_w'])==2756
assert [[F(a) for a in row] for row in r['matrix']]==[[F(a) for a in row] for row in v['C']]
assert 2*F(r['matrix'][-2][-1])==F(-3655,4)
assert rpc([(A,dict(args,detail=dict(v['detail'],next_offset=1)))])[1][0]['isError']
print('Vernier x=1418, w=2 all 144 cells match; R=2756, twice C(36,72)=-3655/4; partial page refused')
conditional,unknown,nonuniform=run([trial(node('goal',equivalentTo='RH')),
    trial(dict(node('goal',equivalentTo='goal'),evidence='unspecified')),
    trial(dict(node('goal'),uniform='no'))])
assert [a['standing'] for a in [conditional,unknown,nonuniform]]==['conditional','unknown','conditional']
assert all(not a['evidenceChecked'] for a in [conditional,unknown,nonuniform])
for c in clocks[-2:]:
    assert c['energy']==c['diagonal']+sum(i['cross'] for i in c['weightedLevels'])
    direct_bill=0
    for r in c['transfer']['rows']:
        a,b,n=r['lo'],r['hi'],r['n']
        assert all(6*c['x']//(r['row']*e)==n<e for e in range(a,b))
        assert sum(mu(e) for e in range(a,b))==r['sum']
        direct_bill+=n*len(r['blocks'])*sum(sum(mu(e) for e in range(l,h))**2 for l,h,_ in r['blocks'])
    assert direct_bill==c['transfer']['transferBound']
print('Direct interval bills, weighted telescoping and dependency warnings passed')
mid=node('b',op='transfer',deps=['c'])
chain=node('goal',op='transfer',deps=['b'])
alias=node('c',equivalentTo='b')
weak=dict(id='b',standing='diagnostic',uniform='yes',equivalentTo='goal')
inter,diag2,shared,split,absent=run([
    trial(chain,mid,alias),trial(chain,weak),
    trial(node('goal',op='sum',deps=['c','b']),mid,alias),
    trial(node('goal',op='sum',deps=['b','d']),mid,node('c',equivalentTo='d'),
          node('d',op='transfer',deps=['e']),node('e',equivalentTo='b')),
    trial(node('goal',op='sum',deps=['b','missing']),weak)])
for case in (inter,shared,split):
    assert case['equivalenceCycles'] and case['standing']==case['path']['b']['standing']=='conditional'
assert diag2['standing']==diag2['path']['b']['standing']==absent['standing']=='diagnostic'
print('Intermediate, shared and cross-branch equivalence cycles and diagnostic precedence passed')
from itertools import product
cases=[]
for x,y in product(['yes','no','unknown'],repeat=2):
    a=dict(base,uniform=x)
    b=dict(goal,uniform=y)
    cases.extend([trial(a,b),trial(a,dict(node('mid'),uniform=y),
                                    node('goal',op='sum',deps=['mid','base']))])
for i,z in enumerate(run(cases)):
    x,y=list(product(['yes','no','unknown'],repeat=2))[i//2]
    other='mid' if i%2 else 'goal'
    assert z['standing']==('unknown' if 'unknown' in (x,y) else 'conditional' if 'no' in (x,y) else 'verified')
    assert z['result']['uniform']==('no' if 'no' in (x,y) else 'unknown' if 'unknown' in (x,y) else 'yes')
    for k,u in [('base',x),(other,y)]:
        assert z['path'][k]['declaredUniform']==z['declarations'][k]['uniform']==u
        if u!='yes':assert k in z['uniformityObligations'][u]
print('18 mixed uniformity cases passed across transfers and branches')
