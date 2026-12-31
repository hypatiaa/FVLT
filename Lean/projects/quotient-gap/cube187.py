"""Exact perturbation and row tests. No full Mobius sum at this scale."""
from math import isqrt,prod
from itertools import combinations
from bisect import bisect_right
n=10**12
H=isqrt(3*n*n)
T=11500
limit=2*10**6
prime=bytearray([1])*(limit+1)
for i in range(2,isqrt(limit)+1):
    if prime[i]:
        prime[i*i::i]=bytes((limit-i*i)//i+1)
small=[i for i in range(T+1,12200) if prime[i]]
large=[i for i in range(1000000,1400000) if prime[i]]
def cluster(source,d,center):
    rows=[]
    for pre in combinations(source,d-1):
        j=bisect_right(source,max(pre[-1],(center-n//1000-1)//prod(pre)))
        for i in range(j,bisect_right(source,(center+n//1000)//prod(pre))):
            pp=pre+(source[i],)
            x=prod(pp)
            assert n<x<=H and min(pp)>T and max(pp)<2*isqrt(n)
            rows.append(x)
            if len(rows)==1000:return rows
    return rows
A=cluster(small,3,166*n//100)
C=cluster(large,2,172*n//100)
def row(x):
    return H-n+min(H,2*n*n//x)-max(n,3*n*n//(2*x))
def zone(U,V,active):
    l,h=2*min(U)*min(V),2*max(U)*max(V)
    assert (3*n*n<l<=h<=4*n*n) if active else (h<=3*n*n or l>4*n*n)
for pos,center in [(True,13*n//10),(False,200*n//169)]:
    B=cluster(large,2,center)
    m=min(map(len,[A,B,C]))
    assert m>0 and len(set(A+B+C))==len(A+B+C)
    zone(A,A,False);zone(C,C,False);zone(A,C,False)
    zone(B,B,pos);zone(A,B,not pos);zone(C,B,False)
    assert min(map(row,B))>max(map(row,A)) and min(map(row,A))>max(map(row,C))
    residual=sum(map(row,A[:m]))-sum(map(row,C[:m]))
    b=0
    while residual>0:
        residual+=row(C[b])-row(B[b])
        b+=1
    sites=sorted([(x,2) for x in A[:m]]+[(x,-2) for x in B[:b]+C[b:m]])
    assert sum(v for x,v in sites)==0
    change=sum(row(x)*v for x,v in sites)
    assert change==2*residual and abs(change)<=2*n
    q=sum(v*w*(1+int(3*n*n<2*x*y<=4*n*n)) for x,v in sites for y,w in sites)
    assert q==(4*b*b if pos else -8*m*b)
    print(pos,m,b,change,q)
