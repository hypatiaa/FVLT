import csv,hashlib
from math import pi
from pathlib import Path
def read(s):
    with open(s) as f:return list(csv.DictReader(f))
assert hashlib.sha256(Path('Height.lean').read_bytes()).hexdigest() in Path('height.log').read_text()
a=read('certified_ranges.csv')
start=35
for row in a:
    assert int(row['first'])==start
    start=int(row['last'])+1
    assert int(row['min_lower'])>0 if row['sign']=='1' else int(row['max_upper'])<0
assert start==1000001
for line in open('checkpoints.txt'):
    r,l,h,b=map(int,line.split())
    print(r,'approx C',6*h/(pi*pi*b),'C < -1/6 by pi squared < 10:',36*h < -10*b)
assert hashlib.sha256(Path('frozen.csv').read_bytes()).hexdigest()=='6ca3f463e10791811e14b19794c468388da2fc761724f1f6d34a57ac3bd18e43'
pred=read('frozen.csv')
obs=read('observed64.csv')
assert len(pred)==len(obs)==24
err=[]
for p,o in zip(pred,obs):
    assert p['N']==o['N'] and p['Y']==o['Y']
    assert o['free']==o['internal']=='0'
    assert 2*int(o['Y'])*max(int(o['jump']),int(o['tail']))<=int(o['N'])
    assert int(o['net'])==2*(int(o['pos'])-int(o['neg']))<0
    err.append(abs(float(p['predicted_net'])/int(o['net'])-1))
print('max relative error',max(err))
print(obs[-1])
