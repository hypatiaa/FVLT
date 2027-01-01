from pathlib import Path
from math import gcd,prod
from collections import Counter
import zipfile,xml.etree.ElementTree as ET
p=Path(__file__).resolve().parent.parent/'factorial-oracle'/'Factorial Oracle.ggb'
if not p.exists():p=Path('../Stable43/main/Lean/projects/factorial-oracle/Factorial Oracle.ggb')
root=ET.fromstring(zipfile.ZipFile(p).read('geogebra.xml'))
for e in root.iter('expression'):
    if e.get('label') in ['n_{3}','n_{7}','k_{1}','k_{2}','z_{1}','z_{2}','z_{0}']:
        print(e.get('label'),e.get('exp'))
for n,t in [(24,1),(6,6),(900,6),(900,1)]:
    D=n//gcd(n,t)
    mult=Counter(n//gcd(n,t*j) for j in range(D))
    assert set(mult)=={d for d in range(1,D+1) if D%d==0}
    c={}
    for d in sorted(mult):
        assert sum(mult[a] for a in mult if d%a==0)==d
        c[d]=int(d==1)-sum(c[a] for a in c if d%a==0)
    print(n,t,D,len(c))
V=[(1,0),(0,1),(-1,-1)]
same=[]
for i in range(3):
 for j in range(3):
  for k in range(3):
    v=[V[(e+h)%3] for h,e in enumerate((i,j,k))]
    if i+j+k==3 and all(sum(a)==0 for a in zip(*v)):
        d=2**i*3**j*5**k
        same.append((d,c[d]))
print(sorted(same))
assert sorted(same)==[(18,0),(20,0),(30,-1),(75,0)]
