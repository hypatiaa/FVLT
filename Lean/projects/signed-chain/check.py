from pathlib import Path
import json, hashlib, graphlib
files = [json.loads(p.read_text()) for p in Path('receipts').glob('*.json')]
by = {r['module']:r for r in files}
for n,r in by.items():
    assert r['verdict']=='PASS' and r['kernelReplayCompleted']
    assert r['targetConstants']==r['auditedConstants'] and not (r['unsafeConstants'] or r['partialConstants'])
    assert set(r['axioms']) <= {'propext','Classical.choice','Quot.sound'}
    assert hashlib.sha256(Path(n+'.lean').read_bytes()).hexdigest()==r['source_sha256']
    for name,sha in r['imports'].items():
        if name=='CoherentEnergyRHBridge':
            assert sha=='97fb1101689c79dabfab1c6db9ffc7ef1da848759e7dde772464fa9ebdad7036'
        else:
            assert by[name]['olean_sha256']==sha
assert set(by)=={p.stem for p in Path('.').glob('*.lean')}
print('Verified',len(by),'module records')
print(*graphlib.TopologicalSorter({n:set(r['imports']) & set(by) for n,r in by.items()}).static_order())
import csv,re
src=Path('AtlasReceipts.lean').read_text(encoding='utf8')
for tag,offset,size in [('original',16,235),('fresh',131,212)]:
    block=src.split('def '+tag+'Rows : List RoundedRow := [')[1].split(']')[0]
    rows=[tuple(map(int,m.split(','))) for m in re.findall(r'⟨([0-9,]+)⟩',block)]
    with open(f'certs{offset}.csv',newline='') as f:
        table=list(csv.reader(f))[1:]
    assert rows==[tuple(map(int,r[:7])) for r in table]
    assert len(rows)==len(set(r[:3] for r in rows))==size
    assert all(x*y<=gap**2 for _,_,_,_,gap,x,y in rows)
    print(tag,len(rows),'integer rows match')
