from math import gcd,isqrt
from collections import Counter,defaultdict
def mobius(a):
    r=1
    for d in range(2,isqrt(a)+1):
        if a%d==0:
            a//=d
            if a%d==0:return 0
            r=-r
    return -r if a>1 else r
for n in [899,900,901,1800]:
    V={a:mobius(a) for a in range(n+1,isqrt(3*n*n)+1) if gcd(a,6)==1 and mobius(a)}
    D=2*n*n
    weights=Counter()
    for a in V:
        for b in V:
            p=a*b
            assert (6*p)%D!=0
            weights[p]+=V[a]*V[b]*(1+int(3*n*n<2*p<2*D))

    X,Y=[sum(w for p,w in weights.items() if p%3==i) for i in (1,2)]
    T=0
    print('n X Y W cross grid',n,X,Y,X+Y,6*X*Y,[j for j in range(10) if n*n%(3*2**j)==0])
    for j in range(D.bit_length()):
        m=1<<j
        slots=defaultdict(lambda:[0]*6)
        for p,w in weights.items():
            slots[p%m][(p//m)%6]+=w
        diff=tail=0
        for r,(a,b,c,d,e,f) in slots.items():
            u,v,w=a-d,e-b,c-f
            Q6=(u-v)**2+(v-w)**2+(w-u)**2
            Q2=(u+v+w)**2
            diff+=Q6-2*Q2
            lanes=[[0,0,0] for _ in range(2)]
            for k,mass in enumerate((a,b,c,d,e,f)):
                lanes[k%2][(r+m*k)%3]+=mass
            (o,x,y),(z,s,t)=lanes
            assert o==z==0 and Q6-2*Q2==-6*(x-s)*(y-t)
            tail+=6*(x*y+s*t)
        T+=m*diff
        assert T+2*m*tail==6*X*Y
        if n==900 and (j<5 or j==D.bit_length()-1):print('j weighted_diff prefix weighted_tail',j,m*diff,T,2*m*tail)
    assert T==6*X*Y and 3*(X+Y)**2==3*(X*X+Y*Y)+T
