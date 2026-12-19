"""Predict from reduced arithmetic before exposing the walker or the signs in its band."""
from density import rows
from math import gcd
import numpy as np, csv
def squarefree(n):
    mask=np.ones(n+1,dtype=bool);mask[0]=False
    for p in range(2,int(n**.5)+1):mask[p*p::p*p]=False
    return mask
def predict(n,y):
    # Every scale d <= n/7 for a nonempty reduced row, so no upper band input.
    sf=squarefree(n//7)
    counts=[0,0]; expected=[0.,0.]
    for a,b,s,density in rows(y):
        d=np.arange(n//(2*a)+1,n//b+1)
        counts[int(s<0)]+=int(np.count_nonzero(sf[d] & (np.gcd(d,6*a*b)==1)))
        expected[int(s<0)]+=n*density
    return (n,y,*expected,*counts,2*(counts[1]-counts[0]))
if __name__=='__main__':
    cases=[(y**3,y) for y in list(range(35,101))+[110,120,128,140,150,160,180,200,225,250]]
    cases+=[((y+1)**3-1,y) for y in (35,41,55,79,100,125,160,200)]
    with open('predictions.csv','w',newline='') as f:
        out=csv.writer(f);out.writerow('N Y est_neg est_pos low_same low_opposite predicted_net'.split())
        for n,y in cases:out.writerow(predict(n,y))
