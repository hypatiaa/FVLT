import csv,hashlib
from pathlib import Path
assert hashlib.sha256(Path('forecast.csv').read_bytes()).hexdigest()=='27c7a655995f9b2975835745d6017fc8379f042f8527ad8bab2f2d57ef5d1db6'
x=list(csv.DictReader(open('forecast.csv')))
y=list(csv.DictReader(open('sweep.csv')))
print('N V Q P anchor reversals H_sign_changes simultaneous forecast_sign_hits total raw_MAE lag1_MAE')
for n in [100000,200000,400000,800000]:
    t=[]
    for p,r in zip(x,y,strict=True):
        assert p['N']==r['N'] and p['Y']==r['Y']
        if int(p['N'])!=n:continue
        L,Q,V,P,H,F=[int(r[k]) for k in ('L','Q','V','P','H','flipped_H')]
        assert H+L==V*V-Q and F-H==4*P*(P+V)
        t.append((float(p['predicted_H']),H,int(p['reversal'])))
    assert len(t)==4001 and all(b for _,b,_ in t)
    z=list(zip(t,t[1:]))
    print(n,V,Q,P,V*V-Q,sum(w for _,_,w in t),sum(b*d<0 for (_,b,_),(_,d,_) in z),
       sum(b*d<0 and w for (_,b,_),(_,d,w) in z),sum(a*b>0 for a,b,_ in t),len(t),
       sum(abs(c-d) for _,(c,d,_) in z)/len(z),sum(abs(b-d) for (_,b,_),(_,d,_) in z)/len(z))
    print('next H from prior H + predicted change MAE',sum(abs(b+c-a-d) for (a,b,_),(c,d,_) in z)/len(z))
    print('number of negative H',sum(b<0 for a,b,w in t),'H range',min(b for a,b,w in t),max(b for a,b,w in t))
    print('L sign hits',sum(a*(b-(V*V-Q))>0 for a,b,w in t))
    corrected=[b-a for a,b,w in t]
    print('corrected range',min(corrected),max(corrected),'sign changes',sum(u*v<0 for u,v in zip(corrected,corrected[1:])))
assert hashlib.sha256(Path('ladder.csv').read_bytes()).hexdigest()=='4132842d1cac04415a4cacb934aed704b01ee530d24856763c2413c1f75478d8'
print('N Y R/N defect/N V^2/N flipped_R/N')
for p,r in zip(csv.DictReader(open('ladder.csv')),csv.DictReader(open('ladder_out.csv')),strict=True):
    assert p['N']==r['N'] and p['Y']==r['Y']
    n,b,L,Q,V,P,H,F=map(int,r.values())
    assert b**3<=n<(b+1)**3 and F-H==4*P*(P+V) and H+L==V*V-Q
    a=float(p['expected_H'])
    print(n,b,(H-a)/n,(L+a)/n,V*V/n,(F-a)/n)

