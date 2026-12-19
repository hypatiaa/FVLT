"""Predict masked coprime cross terms from shared-prime cross terms. No band sums."""
from math import isqrt
import numpy as np, csv
train=[1045,1418,10009,20000,40000,80000,160000,200000]
test=[250003+173117*i for i in range(24)]
N=isqrt(3*max(test))
mu=np.ones(N+1,dtype=np.int64); prime=np.ones(N+1,bool)
for p in range(2,N+1):
 if prime[p]:
  mu[p::p]*=-1;mu[p*p::p*p]=0;prime[p::p]=False
mu[::2]=0;mu[::3]=0
def D(n):return (n+5)//6+(n+1)//6-(n//2+5)//6-(n//2+1)//6
def calc(x,control):
 h=isqrt(3*x);e=np.flatnonzero(mu[:h+1]);n=e[:,None]*e
 a=mu[e]
 if control:a=np.random.default_rng(x+control*10000000).permutation(a)
 u=np.triu(a[:,None]*a*(D(2*x//n)+D(3*x//n)-5*D(x//n))*(n>h),1)
 # Sum -mu(k) for nontrivial common divisors k. Multiples of 2,3 cannot occur.
 shared=np.zeros_like(e)
 for k in e[1:]:
  if 5*k>h:break
  w=u[:,e%k==0]
  shared-=mu[k]*(w.sum(1)**2-(w*w).sum(1))
 energy=(u*u).sum(1)
 total=u.sum(1)**2-energy
 if x<=10009:
  g=np.gcd.outer(e,e)>1;np.fill_diagonal(g,False)
  assert np.array_equal(shared,((u@g)*u).sum(1))
 if not control:
  if x in (1418,10009,200000):assert total.sum()=={1418:1112,10009:-4098,200000:-101534}[x]
  if x==1045:assert (shared[e==19],total[e==19])==(50,230)
 return np.stack((np.full_like(e,x),e,energy,shared,total-shared,total),axis=1)
for control in range(4):
 t=np.vstack([calc(x,control) for x in train]).astype(float)
 slope=(t[:,3]@t[:,4])/(t[:,3]@t[:,3])
 rows=[calc(x,control) for x in test]
 if not control:
  np.savetxt('rows.csv',np.vstack(rows),fmt='%d',delimiter=',',header='x,d,leaf,shared,coprime,Brow',comments='')
  with open('cutoffs.csv','w',newline='') as f:
   w=csv.writer(f);w.writerow(['x','leaf','shared','coprime','B0','positive_rows','negative_rows'])
   for r in rows:w.writerow([r[0,0],*r[:,2:].sum(0),(r[:,5]>0).sum(),(r[:,5]<0).sum()])
 r=np.vstack(rows);s,c,b=r[:,3:].astype(float).T
 mask=(s!=0)&(c!=0)
 print('control',control,'rows',len(r),'slope',slope,'opposite',sum((s*c)<0),'nonzero',sum(mask),'positive shared',sum(s>0),'negative shared',sum(s<0),'positive B0',sum(z[:,5].sum()>0 for z in rows))
 for label,pred in [('zero',0),('compensation',-s),('fitted',slope*s)]:
  print(label,'relative RMSE',np.linalg.norm(c-pred)/np.linalg.norm(c))
 print('B0/x min max',min(z[:,5].sum()/z[0,0] for z in rows),max(z[:,5].sum()/z[0,0] for z in rows))

