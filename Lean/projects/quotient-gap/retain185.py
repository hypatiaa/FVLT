from math import isqrt,gcd,log,sqrt,pi

def run(n):
    H=isqrt(3*n*n)
    M=isqrt(4*n-1)+1
    U=isqrt(isqrt(n))
    prime=bytearray([1])*(H+1)
    f=[1]*(H+1)
    for p in range(2,H+1):
        if prime[p]:
            for i in range(2*p,H+1,p):prime[i]=0
            for i in range(p,H+1,p):
                f[i]*=-1
            for i in range(p*p,H+1,p*p):f[i]=0
    for i in range(H+1):
        if gcd(i,6)>1:f[i]=0
    # Independent direct convolution, scaled ramp numerator.
    L=H//M
    b=[0]*(L+1)
    b[1]=1
    for d in range(1,U+1):
        for j in range(1,L//d+1):
            if gcd(j,6)==1:b[j*d]-=f[d]
    T=[0]*(H+1)
    R=[0]*(H+1)
    for m in range(1,L+1):
        if not b[m]:continue
        for a in range(max(M,n//m)+1,H//m+1):
            T[a*m]+=f[a]*b[m]
            if a<=2*M:R[a*m]+=a*b[m]
    seen=set()
    erased=kept=plus=minus=0
    for p in range(2*M+1,H+1):
        if not prime[p]:continue
        for k in range(n//p+1,H//p+1):
            x=p*k
            assert x not in seen and T[x]==(f[x] if k>U else 0) and R[x]==0
            seen.add(x)
            if not f[x]:continue
            if k<=U:erased+=1
            else:
                kept+=1
                plus+=int(f[x]==1)
                minus+=int(f[x]==-1)
    pop=sum(map(abs,f[n+1:]))
    print(n,pop,erased,kept,plus,minus,kept/pop)
for n in (4096,65536,1048576):run(n)
