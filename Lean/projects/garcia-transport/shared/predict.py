"""No calls for mu, prime lists or factorization above isqrt(N)."""
import csv,math
def pi(n,primes):
    # Count survivors of the small-prime sieve via quotient bins.
    h=math.isqrt(n)
    keys=sorted(set(range(1,h+1))|{n//k for k in range(1,h+1)},reverse=True)
    a={j:j-1 for j in keys}
    for p in primes:
        if p*p>n:break
        prior=a[p-1]
        for j in keys:
            if j<p*p:break
            a[j]-=a[j//p]-prior
    return a[n]
def free6(k):return k-k//2-k//3+k//6
def predict(n):
    h=math.isqrt(n)
    ps=[];m=[1]*(h+1);mark=[False]*(h+1)
    for p in range(2,h+1):
        if mark[p]:continue
        ps.append(p)
        for j in range(p,h+1,p):mark[j]=True;m[j]*=-1
        for j in range(p*p,h+1,p*p):m[j]=0
    p=pi(n,ps)-pi(n//2,ps)
    a=[i for i in range(1,h+1) if m[i] and math.gcd(i,6)==1]
    v=overlap=half=0
    for i in a:
        for j in a:
            k=i*j
            t=-m[i]*m[j]*(free6(n//k)-free6(n//(2*k)))
            v+=t
            if math.gcd(i,j)>1:overlap+=t
            if 2*max(i,j)<=h:half+=t
    return n,h,p,p+v,v,p+(v-overlap),v-overlap,overlap,half,-n/6*sum(m[i]/i for i in a)**2
if __name__=='__main__':
    with open('frozen.csv','w',newline='') as f:
        w=csv.writer(f)
        w.writerow('N root primes composite_sum V disjoint_composite disjoint_V overlap half_root_V smooth_V'.split())
        for n in [900,1001,720720]+[3**k+137*k for k in range(8,16)] + [2**k+9001 for k in range(17,25)]:w.writerow(predict(n))
