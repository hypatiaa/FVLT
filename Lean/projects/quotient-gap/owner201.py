"""Independent sieve, two prime assignments, and direct sliding moments."""
import numpy as np
from math import isqrt
import csv,sys
from pathlib import Path
data=[r for r in csv.DictReader(Path(__file__).with_name("prime201.csv").open()) if r['mode']=='actual']
N=2*max(int(r['n']) for r in data)+2
mu=np.ones(N+1,dtype=np.int8)
hi=np.zeros(N+1,dtype=np.int32)
lo=np.zeros(N+1,dtype=np.int32)
pr=np.ones(N+1,dtype=bool)
for i in range(2,isqrt(N)+1):
    if pr[i]:pr[i*i::i]=False
mu[0]=0
for q in np.flatnonzero(pr[2:])+2:
    mu[q::q]*=-1
    if q*q<=N:mu[q*q::q*q]=0
    hi[q::q]=q
    if q<=isqrt(N):
        v=lo[q::q]
        v[v==0]=q
mu[::2]=0
mu[::3]=0
writer=csv.writer(sys.stdout,lineterminator='\n')
writer.writerow('n h hits least_small least_large greatest_small greatest_large J short moment sum_y2 tail_y'.split())
for r in data:
    n,h=int(r['n']),int(r['h'])
    end=isqrt(3*n*n)
    sites=np.flatnonzero(mu[n+1:end+1])+n+1
    a=mu[sites]
    low=lo[sites]
    high=hi[sites]
    low=np.where(low==0,high,low)
    assert np.array_equal(-mu[sites//low],a) and np.array_equal(-mu[sites//high],a)
    height=k=first=0
    w=np.empty(len(a),dtype=np.int64)
    y=0
    dy=[]
    if n==8000000:
        import itertools
        runstart=0
        records=[]
    for j,x in enumerate(a.tolist()):
        w[j]=-x*height
        height+=x
        y+=x if sites[j]%6==1 else -x
        if abs(height)==h:
            if n==8000000:
                sl=slice(runstart,j+1)
                signs=a[sl].astype(np.int64)
                xx=sites[sl]
                imag=signs*np.where(xx%6==1,1,-1)
                def pair(mask):
                    return [int(signs[mask].sum()),int(imag[mask].sum())]
                records.append([int(sites[j]),len(xx),*pair(xx%6==1),*pair(xx%6==5),
                   *pair(low[sl]%6==1),*pair(low[sl]%6==5),*pair(high[sl]%6==1),*pair(high[sl]%6==5),*pair(xx%11==0)])
                runstart=j+1
            dy.append((int(sites[j]),height,y))
            y=0
            if k==0:first=int(sites[j])
            height=0
            k+=1
    ls=int(w[low<=h].sum())
    lg=int(w[low>h].sum())
    us=int(w[high<=h].sum())
    ug=int(w[high>h].sum())
    assert ls+lg==us+ug
    assert [len(a),k,height,ls,lg,first]==[int(r[key]) for key in ('occupied','pulses','tail','small_owner_work','other_owner_work','first_hit')]
    J=h//4
    pref=np.cumsum(mu[n+1:end+J],dtype=np.int64)
    diff=pref[J-1:].copy()
    diff[1:]-=pref[:-J]
    L=int(abs(diff).sum())
    M=int((diff**2).sum())
    assert len(diff)==end-n and L*L<=n*M
    assert J*k*h<=2*L+2*J**2
    assert J*k*h*h<=J*n+2*h*L+2*J*J*(2*n+h)
    writer.writerow([n,h,k,ls,lg,us,ug,J,L,M,sum(v*v for i,t,v in dy),y])
    if n==8000000:
        with open("prime_sky201.csv","w",newline="") as out:
            wri=csv.writer(out,lineterminator="\n")
            wri.writerow(["endpoint","twice_real","twice_imag_over_sqrt3","four_norm_sq"])
            for i,t,v in dy:wri.writerow([i,t,v,t*t+3*v*v])
        with open("prime_runs201.csv","w",newline="") as out:
            wr=csv.writer(out,lineterminator="\n")
            wr.writerow(["endpoint","occupied"]+[name+"_"+v for name in ("res1","res5","least1","least5","greatest1","greatest5","div11") for v in ("S","Y")])
            for row,(_,t,v) in zip(records,dy):
                for col in [2,6,10]:
                    assert row[col]+row[col+2]==t and row[col+1]+row[col+3]==v
                wr.writerow(row)
        print([(i,j) for i,t,v in dy for j,u,w in dy if t==u and w==16*v and v],file=sys.stderr)
