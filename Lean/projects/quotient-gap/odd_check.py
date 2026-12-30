"""Run python -B odd_check.py > odd.csv beside grid_check.py, grid.csv, fold.csv."""
import csv
import sys
from collections import Counter
from pathlib import Path

here=Path(__file__).resolve().parent
base=here if (here/'grid.csv').exists() else here.parent/'SmallGrid'
sys.path.insert(0,str(base))
from grid_check import grid,sieve

def chi(x):
    return {1:1,5:-1,7:-1,11:1}[x%12]

def control(V,n,Q):
    def band(l,h):
        return [a for a in V if a%12==1 and l*n<100*a<=h*n]
    A,B,C=band(101,110),band(160,165),band(130,136)
    m=min(len(A),len(B),len(C))
    def form(X,Y,target):
        z={a:1 for a in X[:m]}
        z.update({a:-1 for a in Y[:m]})
        assert sum(z.values())==0 and sum(chi(a)*v for a,v in z.items())==0
        total=early=0
        for a in z:
            for b in z:
                g=z[a]*z[b]*(1+(3*n*n<2*a*b<=4*n*n))
                total+=g
                if a!=b and (a+b)%Q: early+=g
        assert total==target and abs(total-early)<=8*m
        return early
    return m,form(A,B,-2*m*m),form(C,B,m*m)

def check(f,old):
    n,H,Q,L=[int(f[k]) for k in ('n','H','Qstar','L')]
    mu=sieve(H)
    V=[a for a in range(n+1,H+1) if mu[a]]
    v3=[0]*(2*H+1)
    for i in range(3,2*H+1,3): v3[i]=v3[i//3]+1
    bins=Counter()
    P=M=A=edges=0
    for i,a in enumerate(V):
        for b in V[i+1:]:
            u,d=a+b,b-a
            if u%Q==0: continue
            w=1+(3*n*n<2*a*b<=4*n*n)
            P+=w*(mu[a]+mu[b])**2
            M+=w*(mu[a]-mu[b])**2
            A+=2*w
            edges+=1
            t=max(d&-d,u&-u).bit_length()-3
            s=max(v3[d],v3[u])-1
            z=chi(a)*chi(b)
            assert z==(1 if d%4==0 else -1)*(1 if d%3==0 else -1)
            bins[t,s,z]+=2*mu[a]*mu[b]*w
    assert edges==int(old['early_pairs']) and P-A==A-M==L==sum(bins.values())
    E=O=J=C=exactJ=exactC=same=mixed=0
    for (t,s,z),v in bins.items():
        k,e=grid(2*H,t,s)
        E+=k*v
        O+=z*k*v
        J+=(1+z)*k*v
        C+=((1+z)*k-1)*v
        exactJ+=(e+z*k)*v
        exactC+=(e+z*k-1)*v
        if z==1: same+=v
        else: mixed+=v
        if 72*2**t*3**s<=2*H: assert e==k==0
    assert E==int(old['S']) and J==E+O and exactJ==int(old['exact_S'])+O
    assert J-C==exactJ-exactC==L==same+mixed
    return n,edges,same,mixed,E,O,J,C,exactJ,exactC,P,A,M,L,*control(V,n,Q)

if __name__=='__main__':
    fold=here/'fold.csv' if base==here else here.parent/'ConductorFold'/'fold.csv'
    prev={r['n']:r for r in csv.DictReader((base/'grid.csv').read_text().splitlines())}
    print('n,edges,same,mixed,EE,OO,joint,complement,exact_joint,exact_complement,plus,main,minus,L,control_m,negative_control,positive_control')
    for f in csv.DictReader(fold.read_text().splitlines()):
        print(*check(f,prev[f['n']]),sep=',')
