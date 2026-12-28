"""Read-only three-branch Fourier instrument. No viewer or network dependency."""
from decimal import Decimal
from fractions import Fraction as F
from math import pi, cos, sin, gcd, hypot
from urllib.parse import urlencode

NAME = "CombinedFourierInstrument"
PENS = {"odd":(-1,0,1),"both":(-1,1),"-1":(-1,),"0":(0,),"1":(1,)}
def require(ok):
    if not ok:
        raise ValueError("Check ranges, mapping or mode-specific inputs.")

def decimal(x):
    require(type(x) in (int,float,Decimal))
    d=Decimal(str(x))
    require(d.is_finite() and -12<=d.as_tuple().exponent<=6 and len(d.as_tuple().digits)<=18)
    return d

def sieve(n):
    mu=[1]*(n+1)
    mu[0]=0
    prime=bytearray([1])*(n+1)
    for p in range(2,n+1):
        if not prime[p]:continue
        for j in range(p,n+1,p):
            prime[j]=0
            mu[j]=-mu[j]
        for j in range(p*p,n+1,p*p):mu[j]=0
    M=[0]*(n+1)
    for j in range(1,n+1):M[j]=M[j-1]+mu[j]
    return mu,M

def oracle(d):
    require(set(d)<=dict(N=0,Q=0,a=0,k=0).keys())
    q,n,a,k=[d.get(j,v) for j,v in zip(('Q','N','a','k'),(8,30,1,5))]
    require(q in (8,21) and 1<=a<q and gcd(a,q)==1 and 1<=k<=n)
    _,M=sieve(n)
    def row(j):
        return -M[n//j]*((a*j)%q)
    sectors={str(j):0 for j in range(1,q+1) if q%j==0}
    for j in range(1,n+1):sectors[str(gcd(j,q))]+=row(j)
    return dict(operation='oracle',Q=q,N=n,a=a,k=k,sector=gcd(k,q),mertens=M[n//k],
        residue=(a*k)%q,rowNumerator=row(k),sectorNumerators=sectors,
        denominator=q,totalNumerator=sum(sectors.values()),scope='Exact real oracle at a single unit. No phasor lift.')

def multiply(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():out[i+j]=out.get(i+j,0)+x*y
    return out

def laurent(w,rho,epsilon):
    # x=exp(i*pi*t2*s/Q), reflected x'=epsilon/x, doubled x^2
    e={}
    for i,u in w.items():
        for j,v in w.items():e[i-j]=e.get(i-j,0)+u*v*rho**2
    d=multiply(e,{-k:(-v if epsilon==-1 and k%2 else v) for k,v in e.items()})
    for k,v in e.items():d[2*k]=d.get(2*k,0)-v
    return {str(k):str(v) for k,v in sorted(d.items()) if v}

def reduce24(poly):
    # z = exp(i*pi/12), Phi_24 = z^8-z^4+1
    a=[F(0)]*24
    for k,v in poly.items():a[k%24]+=v
    for k in range(23,7,-1):
        a[k-4]+=a[k]
        a[k-8]-=a[k]
    return a[:8]

def describe(poly):
    a=reduce24(poly)
    # sqrt(3) = 2*z^2-z^6
    out=dict(powerBasis=[str(x) for x in a],zero=not any(a))
    if not any(a[i] for i in (1,3,4,5,7)) and a[2]==-2*a[6]:
        out.update(rational=str(a[0]),sqrt3=str(-a[6]))
    return out

def exact(w,q,t,s,beta,rho):
    u=12*t*s/q
    v=24*s-u
    if u.denominator!=1 or v.denominator!=1 or (0 in w and beta%10):
        return None
    def energy(step):
        p={i:(i*int(step) if i else -beta//10) for i in w}
        e={}
        for i,x in w.items():
            for j,y in w.items():
                k=p[i]-p[j]
                e[k]=e.get(k,0)+rho*rho*x*y
        return e
    a,b,c=energy(u),energy(v),energy(2*u)
    product=multiply(a,b)
    defect=product.copy()
    for k,x in c.items():defect[k]=defect.get(k,0)-x
    return {k:describe(x) for k,x in dict(energy=a,reflected=b,product=product,doubled=c,defect=defect).items()}

def pair(z):return [z.real,z.imag]
def sample(q,t1,t,s,r,beta,w):
    u=pi*t1*s
    b=1/hypot(1,r);a=r*b
    items=[];z={}
    for c,value in w.items():
        v=pi*beta/120 if c==0 else -pi*c*t*s/q
        ph=u-v
        h=complex(cos(ph),sin(ph))
        z[c]=r*value*h
        cliff=[a*cos(u),a*sin(u),b*cos(v),b*sin(v)]
        torus=[x/(1-cliff[3]) for x in cliff[:3]]
        items.append(dict(c=c,weight=value,u=u,v=v,phase=ph,
            paired=[h.real,cos(u+v) if c else h.real],shadow=[torus[0],torus[2]],
            circle=pair(h),clifford=cliff,torus=torus,hopf=[2*a*b*h.real,2*a*b*h.imag,a*a-b*b],
            quotient=pair(r*h),weighted=pair(z[c])))
    total=sum(z.values(),0j)
    cross=[dict(branches=[i,j],value=2*(z[i]*z[j].conjugate()).real) for i in z for j in z if i<j]
    diag=sum(abs(x)**2 for x in z.values())
    return dict(t2=t,s=s,branches=items,sum=pair(total),magnitude=abs(total),energy=abs(total)**2,
        diagonal=diag,interference=cross,reconstructionResidual=abs(total)**2-diag-sum(x['value'] for x in cross))

def coherent(d):
    require(set(d)<= {'X','B'})
    x,b=d.get('X',100),d.get('B',6)
    require(1<=x<=1000 and 1<=b<=100000)
    _,M=sieve(x)

    J=[F(1)]*(x+1)
    for k in range(1,x+1):
        if k>1 and J[k]==1:
            for j in range(k,x+1,k):J[j]*=F(k*k-1,k*k)
    cache={}
    def prefix(y):
        if y not in cache:
            cache[y]=sum((F(M[y//k],k) for k in range(1,y+1) if gcd(k,b)==1),F(0))
        return cache[y]
    E=sum(J[r]*prefix(x//r)**2 for r in range(1,x+1) if gcd(r,b)==1)
    return dict(operation='coherent',X=x,B=b,M=M[x],S=str(prefix(x)),energy=str(E),
                squeeze=prefix(x)**2<=E,scope='Exact finite fractions only.',
                viewerQuery='?'+urlencode(dict(X=x,B=b))+'#coherent')

def corrected(s,ds,mu,q):
    # Same Euler-Maclaurin cutoff and shifted log Gamma as viewer v0.6.
    from cmath import log, exp, sin
    from math import ceil, sqrt
    m=ceil(abs(s.imag))+20
    z=sum(k**(-s) for k in range(1,m))+m**(1-s)/(s-1)+m**(-s)/2
    rising=s
    fact=2
    for k,b in enumerate([1/6,-1/30,1/42,-1/30,5/66,-691/2730,7/6,-3617/510],1):
        z+=b/fact*rising*m**(1-s-2*k)
        rising*=(s+2*k-1)*(s+2*k)
        fact*=(2*k+1)*(2*k+2)
    u=1-s
    shift=0j
    while u.real<12:
        shift+=log(u)
        u+=1
    lg=(u-.5)*log(u)-u+log(2*pi)/2-shift
    lg+=sum(c/u**(2*k+1) for k,c in enumerate([1/12,-1/360,1/1260,-1/1680]))
    chi=exp(s*log(2)+(s-1)*log(pi)+log(sin(pi*s/2))+lg)
    length=int(sqrt(abs(s.imag)/(2*pi)))
    a=sum((k**(-s) for k in range(1,length+1)),0j)
    b=chi*sum(k**(s-1) for k in range(1,length+1))
    return dict(zeta=pair(z),eta=pair((1-2**(1-s))*z),
        shell=pair(z*sum(mu[q//k]*k**(1-s) for k in ds)) if q>1 else None,
        twins=dict(length=length,A=pair(a),minusB=pair(-b),remainder=pair(z-a-b)),
        scope='Numerical Euler-Maclaurin estimate. Twins remainder by subtraction. Q=1 has no convergent shell here.')

def phasor(d):
    from math import sqrt
    require(set(d)<= {'N','Q','sigma','height'})
    n,q=d.get('N',120),d.get('Q',12)
    sig,t=map(lambda k:float(decimal(k)),(d.get('sigma',.5),d.get('height',14.134725)))
    require(1<=n<=10000 and 1<=q<=64 and .05<=sig<=.95 and 0<=t<=199)
    mu,_=sieve(q)
    ds=[k for k in range(1,q+1) if q%k==0]
    C=[sum(k*mu[q//k] for k in ds if j%k==0) for j in range(1,q+1)]
    P=[0j]
    A=H=eta=R=0j
    for j in range(1,n+1):
        z=j**complex(-sig,-t)
        P.append(P[-1]+z)
        a=(2,sqrt(3),1,0,-1,-sqrt(3),-2,-sqrt(3),-1,0,1,sqrt(3))[j%12]
        sign=1 if j%2 else -1
        A+=a*z
        H-=sign*a*z
        eta+=sign*z
        R+=C[(j-1)%q]*z
    folded=sum(mu[q//k]*k**complex(1-sig,-t)*P[n//k] for k in ds)
    settings=dict(Q=q,N=n,sigma=sig,height=t)
    return dict(operation='phasor',corrected=corrected(complex(sig,t),ds,mu,q),settings=settings,coefficients=C,first=C[0],
        shell=pair(R),shellTail=pair(R-C[0]),folded=pair(folded),error=abs(R-folded),
        eta=pair(eta),etaTail=pair(eta-1),rawPrefix=pair(P[-1]),
        mod12=dict(pair1_11=pair(A),pair5_7=pair(H),joint=pair(A+H),
            separateEnergy=abs(A)**2+abs(H)**2,cross=2*(A*H.conjugate()).real,jointEnergy=abs(A+H)**2),
        viewerQuery='?'+urlencode(settings)+'#phasor',
        scope='Integer coefficients c_Q(1..Q). Floating finite prefixes [real,imag]. Mod 12 is a fixed comparison. No infinite-series or zero certificate.')

def instrument(operation='read',**d):
    if operation=='phasor':return phasor(d)
    if operation=='coherent':return coherent(d)
    require(not {'sigma','height','X','B'}&d.keys())
    if operation=='oracle':return oracle(d)
    require(operation=='read' and not {'a','k'}&d.keys())
    q,t1,t,beta,pens=[d.get(k,v) for k,v in zip(('Q','t1','t2','betaIndex','pens'),(6,1,5,0,'odd'))]
    r=decimal(d.get('rho',1)); tick=decimal(d.get('s',0.5))
    require(Decimal('0.2')<=r<=5)
    period=F(2*q,gcd(q*t1,t) or 1)
    require(0<=F(tick)<=period)
    mode=d.get('weightMode','unit')
    used={'unit':set(),'explicit':{'weights'},'mobius':{'indices'},'mertens':{'indices','N'}}[mode]
    require((set(d)&{'weights','indices','N'})<=used)
    ids=d.get('indices',[5,6,7])
    if mode=='explicit':
        require('weights' in d)
        vals=d['weights']
    elif mode=='unit':vals=[1]*3
    elif mode=='mobius':
        mu,_=sieve(max(ids))
        vals=[mu[j] for j in ids]
    else:
        n=d.get('N',30)
        require(max(ids)<=n)
        _,M=sieve(n)
        vals=[M[n//j] for j in ids]
    w={c:vals[c+1] for c in PENS[pens]}
    rows=[dict(c=c,k=ids[c+1] if 'indices' in used else None,weight=vals[c+1],active=c in w) for c in (-1,0,1)]
    def at(gear,scale):return sample(q,t1,gear,float(tick)*scale,float(r),beta,w)
    A,B,C=at(t,1),at(2*q-t,1),at(t,2)
    product=A['energy']*B['energy']
    cert=exact(w,q,t,F(tick),beta,F(r))
    patterns={}
    if not beta or 0 not in w:
        for key,eps in [('integer',1),('oddHalf',-1)]:
            coeff=laurent(w,F(r),eps)
            patterns[key]=dict(identity=not coeff,defectLaurent=coeff)
    settings=dict(Q=q,t1=t1,t2=t,rho=format(r,'f'),betaIndex=beta,pens=pens,s=format(tick,'f'))
    suffix='?'+urlencode(dict(instrument=50,**settings))+'#energyProduct' if mode=='unit' else None
    return dict(operation=operation,settings=settings,period=str(period),weightMode=mode,mapping=rows,
        N=d.get('N',30) if mode=='mertens' else None,primary=A,reflected=B,doubled=C,
        product=product,defect=product-C['energy'],exact24=cert,patterns=patterns,
        viewerQuery=suffix,scope='Numerical geometry. Only exact24 and Laurent certificates decide equality. Non-unit weights are experimental.')

def install(wire,register):
    def call(**kw):
        """Read three Fourier pens at s. Return Lissajous, Clifford, Hopf, complex interference and E(t2,s) E(2Q-t2,s) minus E(t2,2s). Defaults Q=6, t1=1, t2=5, s=0.5, rho=1. Branch order -1,0,1. Indices default 5,6,7. Mertens uses N=30 by default. Separate oracle operation accepts Q=8 or 21, N,a,k only. phasor accepts N up to 10000, Q, sigma, height for eta, Ramanujan shells and complementary mod-12 energy. coherent accepts X up to 1000 and B for exact fractions. Read-only."""
        try:return instrument(**kw)
        except (ValueError,ArithmeticError,KeyError,TypeError,IndexError):
            raise wire.engine.ToolError('INVALID_ARGUMENT','Check operation, period, weights and index bounds.') from None
    def integer(a,b):return dict(type='integer',minimum=a,maximum=b)
    def triple(a,b):return dict(type='array',minItems=3,maxItems=3,items=integer(a,b))
    register(NAME,call,['read','oracle','phasor','coherent'],
        sigma=dict(type='number',minimum=0.05,maximum=0.95),height=dict(type='number',minimum=0,maximum=199),
        X=integer(1,1000),B=integer(1,100000),Q=integer(1,64),t1=integer(-8,8),t2=integer(-32,32),
        betaIndex=integer(0,239),pens=dict(type='string',enum=list(PENS)),s=dict(type='number',minimum=0,maximum=128),
        rho=dict(type='number',minimum=0.2,maximum=5),weightMode=dict(type='string',enum=['unit','explicit','mobius','mertens']),
        weights=triple(-10000,10000),indices=triple(1,100000),N=integer(1,100000),a=integer(1,20),k=integer(1,100000))

