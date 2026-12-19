# Frozen block test. Reveal one full value at the start of each block.
import mask
mask.Y=1000000
mask.mu,mask.fac=mask.sieve(mask.Y)
from mask import run,margin,S
from math import pi
from collections import Counter
from hashlib import sha256
import csv
start=400000
block=16384
stats=[Counter() for i in range(5)]
worst=[0]*5
with open('holdout.csv','w',newline='') as f:
    w=csv.writer(f)
    w.writerow(['height','constant','d1','d31','d211','raw211','full','Tlow','Thigh'])
    for b,z in run():
        if b<start:continue
        if (b-start)%block==0:
            anchor=z
            continue
        preds=[anchor[-1]]
        for (a,c),(l,h) in zip(anchor[:-1],z[:-1]):
            preds.append((anchor[-1][0]+l-c,anchor[-1][1]+h-a))
        preds.append(z[2])
        # Score only after constructing predictions.
        truth=z[-1]
        for j,p in enumerate(preds):
            stats[j][margin(p),margin(truth)]+=1
            err=max(abs(p[0]-truth[1]),abs(p[1]-truth[0]))
            worst[j]=max(worst[j],err)
        if b%1000==0 or b==start+1:
            w.writerow([b,*[3*(l+h)/S/pi**2 for l,h in preds+[truth]],*truth])
for k,c,m in zip(['constant','d1','d31','d211','raw211'],stats,worst):
    print(k,c,'max T error numerator over 10^48',m,'approx C error',6*m/S/pi**2)
