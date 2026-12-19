from pathlib import Path
import csv
import hashlib
import sys
sys.path.insert(0,'../latent')
from density import rows
# Independently sweep a dyadic ladder in the proved height regime.
def freeze():
    c=[0.]*401
    for a,b,s,f in rows(400):c[b]+=2*s*f
    for i in range(1,len(c)):c[i]+=c[i-1]
    with open('ladder.csv','w',newline='') as f:
        out=csv.writer(f);out.writerow(['N','Y','expected_H'])
        for k in range(16,26):
            n=2**k;y=1
            while (y+1)**3<=n:y+=1
            out.writerow([n,y,-n*c[y]])
if __name__=='__main__':freeze()
