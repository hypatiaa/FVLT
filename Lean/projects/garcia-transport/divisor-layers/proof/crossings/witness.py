src=open("masked.py").read().split("def score")[0].replace("2**24+8192","2**19")
exec(src)
n=np.arange(2**18,2**19);x=C(n)
hits=n[x*(x-2*old(n)/(n*(n+1)))<0]
assert len(hits)==1
n=int(hits[0]); assert w[n]==0
D=2**80
def bounds(h):
    v=0
    for a in range(h//2+1,h):
        if a%2==0 or a%3==0:continue
        p=a;sg=1;den=1
        while p>1:
            q=int(lp[p]);p//=q
            if p%q==0:sg=0;break
            sg*=-1;den*=q+1
        v+=D*sg*(2*a-h)//(den*h)
    return [v,v+h]
b=bounds(n);c=bounds(n+1)
assert b[1]<0<c[0] or c[1]<0<b[0]
print(json.dumps(dict(n=n,divisor=int(lp[n]),denominator=D,before=b,after=c)))
