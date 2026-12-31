from math import isqrt
from pathlib import Path
import csv

def row(X,U):
    R=isqrt(X)
    edges=[U]
    while edges[-1]<R:
        edges.append(min(R,2*edges[-1]))
    edges.append(2*R)
    blocks=list(zip(edges,edges[1:]))
    assert all(U<=m<=R and m<b<=2*m for m,b in blocks)
    mu=[0,1]+[0]*(3*X-1)
    for k in range(1,3*X+1):
        for n in range(2*k,3*X+1,k):
            mu[n]-=mu[k]
    partner=[0]*(3*X+1)
    for k in range(U+1,3*X+1):
        for n in range(k,3*X+1,k):
            partner[n]+=mu[k]
    counts=[0,0]
    near=0
    direct=[0,0]
    costs=[[0]*(2*len(blocks)) for _ in direct]
    for d in range(U+1,3*X//(U+1)+1):
        for q in range(max(U,X//d)+1,3*X//d+1):
            sw=int(d>2*R)
            m,n=(q,d) if sw else (d,q)
            i,=[i for i,(a,b) in enumerate(blocks) if a<m<=b]
            a=blocks[i][0]
            assert X<3*a*n and a*n<=3*X
            counts[sw]+=1
            near+=min(d,q)>R
            for j in range(2):
                def chi(x):
                    return {1:1,5:(-1)**j}.get(x%6,0)
                direct[j]+=mu[d]*partner[q]*chi(d*q)
                costs[j][2*i+sw]+=mu[d]*partner[q]*chi(d)*chi(q)
    for s,v in zip(direct,costs):
        assert sum(v)==s and s*s<=len(v)*sum(x*x for x in v)
    return [X,U,len(blocks),*counts,near,*direct]

if __name__=='__main__':
    with Path(__file__).with_name('scale99.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('X U blocks_per_side direct_pairs swapped_pairs both_above_root even_sum odd_sum'.split())
        for X in (100,120,899,900,901,5005,10000):
            for U in (3,isqrt(X)//2,isqrt(X)):
                w.writerow(row(X,U))
