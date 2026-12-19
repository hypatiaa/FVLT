from math import gcd,pi
def rows(Y):
    mu=[1]*(Y+1); rho=[1.]*(Y+1)
    for p in range(2,Y+1):
        if rho[p]!=1:continue
        for i in range(p,Y+1,p):
            mu[i]*=-1; rho[i]*=p/(p+1)
        for i in range(p*p,Y+1,p*p):mu[i]=0
    for b in range(2,Y+1):
        if not mu[b] or gcd(b,6)>1:continue
        for a in range(b//2+1,b):
            if mu[a] and gcd(a,6*b)==1:
                yield a,b,mu[a]*mu[b],3/pi**2*rho[a]*rho[b]*(1/b-1/(2*a))
if __name__=='__main__':
    c=0;prev=0
    for a,b,s,d in rows(2000):
        if b!=prev and c<0:print(prev, c)
        c+=2*s*d;prev=b
