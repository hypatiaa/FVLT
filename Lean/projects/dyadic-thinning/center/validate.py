from collections import Counter
from math import isqrt
def read(f):
 for l in open(f):yield tuple(map(int,l.split()))
ticks=Counter(read('recomputed'))
assert ticks==Counter(read('regen/ticks'))
pool=Counter()
for d,q,z in ticks.elements():
 k=(abs(z)-1).bit_length()-1
 pool[d,q%72,int(z>0),k]+=1
S=Counter();D=Counter();flow=Counter()
for d,j,n,q,sg,k in read('newcross'):
 r=71-q
 assert n>0 and k>=5 and (d+2*q+1)%6==(j+2*r+1)%6==0 and d%6==1 and j%6==5
 D[d,q,sg,k]+=n;S[j,r,sg,4]+=n;flow[d,j]+=n
for key,n in (D+S).items():assert n<=pool[key]**2*4**(key[-1]-4)
used=Counter()
for d,j,n in read('300482.loop.flow'):
 if d%6!=j%6:used[d,j]+=n
assert used==flow and sum(used.values())==2731
print('verified',len(ticks),'prime packets,',len(flow),'cross edges,',len(set(d for d,j in flow)),'bills,',len(set(j for d,j in flow)),'donors,',sum(used.values()),'slots')
print('clock residues',Counter({q:sum(n for (d,t,s,k),n in D.items() if t==q) for d,q,s,k in D}))
