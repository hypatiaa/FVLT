from math import gcd,isqrt
from random import Random
from collections import Counter
from bisect import bisect_right
print('X,h,K,mode,radical,D,pulses,hits,rankNumerator,siblingPairs,violations')
for variant in (2,12):
 for h in (16,32,64,128):
  X=h**3;H=h*h;end=isqrt(3*X*X);N=end-X;K=(N+H-1)//H
  mu=[1]*(end+1);seen=bytearray(end+1)
  for p in range(2,end+1):
   if seen[p]:continue
   seen[p::p]=bytes([1])*(end//p)
   for n in range(p,end+1,p):
    mu[n]*=-1
    if n%(p*p)==0 or p<5:mu[n]=0
  pos=[n for n in range(X+1,end+1) if mu[n]]
  g=mu[:];signs=[mu[n] for n in pos];Random(X).shuffle(signs)
  for n,v in zip(pos,signs):g[n]=v
  for R in (35,385):
   ds=[n for n in range(1,R+1) if R%n==0]
   parents=sorted({n//gcd(R,n) for n in pos})
   cnt=Counter(n%12 for n in parents if n>X)
   best=1;D=12
   pulses=[n for n in parents if n>X and n%12==best and ((n-X-1)//D)%2==0]
   assert all(b-a>=D for a,b in zip(pulses,pulses[1:]))
   if variant==2:
    D=2;best=max(cnt,key=cnt.get)
    pulses=[n for n in parents if n>X and n%12==best][D-1::D]
   pulse={n:(-1)**(i//(3*h)) for i,n in enumerate(pulses)}
   sigma={};cnt=Counter()
   for n in parents:
    if n in pulse:sigma[n]=pulse[n]
    else:sigma[n]=(-1)**cnt[n%12];cnt[n%12]+=1
   ctrl=[0]*(end+1)
   for n in pos:
    d=gcd(R,n);ctrl[n]=mu[d]*sigma[n//d]
   assert all(abs(ctrl[n])==abs(mu[n]) for n in range(X+1,end+1))
   for mode,w in [('actual',mu),('shuffle',g),('control',ctrl)]:
    rows={};pairs=bad=hits=v=0;stops=[]
    for n in pos:
     d=gcd(n,R);a=n//d;sig=w[n]*mu[d]
     prior=rows.setdefault(a,[])
     pairs+=len(prior);bad+=sum(z!=sig for z in prior);prior.append(sig)
     v+=w[n]
     if abs(v)==h:hits+=1;stops.append(n);v=0
    if mode!='shuffle':assert bad==0
    if mode=='control' and h>4*len(ds):
     for i in range(3*h-1,len(pulses),3*h):
      lo=X if i<3*h else pulses[i-3*h]
      assert bisect_right(stops,pulses[i])>bisect_right(stops,lo)
    W=w[X+1:end+1]+[0]*(K*H-N);L=h//8
    vals=[sum(W[i:i+L]) for i in range(0,K*H,L)]
    rank=0
    while L<H:
     k=(H//L).bit_length()-2
     children=list(zip(vals[::2],vals[1::2]))
     turns=sorted(((abs(a)+abs(b)-abs(a+b))//2 for a,b in children),reverse=True)
     rank+=2**(k//4)*sum(turns[:K])**2
     vals=[a+b for a,b in children];L*=2
    rank+=sum(map(abs,vals))**2
    print(X,h,K,mode,R,D,len(pulses) if mode=='control' else 0,hits,rank,pairs,bad,sep=',')
