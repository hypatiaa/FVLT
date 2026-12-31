import numpy as np,ctypes as C,csv,time
scan=C.CDLL('./scan.so').scan;scan.restype=C.c_long
scan.argtypes=[C.c_int]+[C.c_void_p]*5
modes='actual residual cap fixedCost bestCost fixed best exactBest actualRatio capRatio fixedRatio bestRatio'.split()
mu=np.ones(16385,int);p=np.ones(len(mu),bool)
for j in range(2,len(mu)):
 if p[j]:mu[j::j]*=-1;mu[j*j::j*j]=0;p[j*j::j]=False
def data(U,N,r):
 n=np.arange(U+1,N+1,dtype=np.int32);n=n[(n%6==r)&(mu[n]!=0)]
 assert len(n)<3000 and N//2<8*1260
 x=np.log(n)-np.log(U*N)/2
 t=np.arange(-24,925);w=mu[n]/n
 v=np.zeros((len(t),len(n)),complex);rad=np.zeros(v.shape)
 v[::4]=np.exp(-1j*np.outer(t[::4],x))*w
 for h in (2,1):
  j=np.arange(h,len(t),2*h);j=j[(j>=7*h)&(j+7*h<len(t))]
  for d,b in [(1,1225),(3,-245),(5,49),(7,-5)]:
   v[j]+=b*(v[j-d*h]+v[j+d*h])/2048
   rad[j]+=abs(b)*(rad[j-d*h]+rad[j+d*h])/2048
  rad[j]+=560/2048*abs(w)*(h*x)**8
 z=np.exp(-1j*np.outer(np.arange(901),np.log(n)))*w
 assert np.all(abs(v[24:-24]-z*np.exp(1j*np.outer(np.arange(901),[np.log(U*N)/2])))<=rad[24:-24]+1e-11*abs(w))
 return n,z,v[24:-24],rad[24:-24]
start=time.time()
with open('maxima.csv','w') as f:
 writer=csv.writer(f);writer.writerow('U N lane k metric maximum a b diag actual residual cap fixedCost bestCost sites'.split())
 for U,N in [(1920,4096),(7680,16384)]:
  for r in (1,5):
   n,z,v,rad=data(U,N,r)
   expected=sum(int(np.searchsorted(n,2*(int(x)-1),side='right'))-i for i,x in enumerate(n))
   print(U,N,r,len(n),expected,sum(min(N,2*i)-i for i in range(U,N)))
   for k in range(901):
    out=np.zeros((12,10))
    count=scan(len(n),*[b.ctypes.data for b in (n,z[k],v[k],rad[k],out)])
    assert count==expected,(count,k)
    for m,row in zip(modes,out):writer.writerow([U,N,r,k,m,*row])
    if k%100==0:print(r,k,round(time.time()-start,2));f.flush()
print('PASS')
