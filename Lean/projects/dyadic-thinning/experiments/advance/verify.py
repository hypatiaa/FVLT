import csv,math
def data(f):return [list(map(int,l)) for l in list(csv.reader(open(f+'.csv')))[1:]]
scan=data('scan')+data('extra')
parts=data('parts')
lookup={}
for a in scan+parts:
 h,x,y,r,q,d,s,B,P,q0,d0,s0=a
 assert math.isqrt(3*x)==math.isqrt(3*y)==h and r in (1,5)
 assert not d or (1<=s<=d and s%6==d%6==r and P<B and d//(d-s+1)+1==q)
 assert lookup.setdefault((h,x,y,r),q)==q
def walk(h,x,y):
 q=max(lookup[h,x,y,r] for r in (1,5))
 if q<=3:return 1,q
 assert x<y
 m=(x+y)//2
 a,b=walk(h,x,m);c,d=walk(h,m+1,y)
 return a+c,max(b,d)
hs=sorted({a[0] for a in scan})
assert hs[:8001]==list(range(8000,16001)) and len(hs)==8021
for g in [hs[:8001],hs[8001:]]:
 n=0;counts=[0]*4;bands=0
 for h in g:
  x=(h*h+2)//3;y=((h+1)**2-1)//3
  t,q=walk(h,x,y);n+=y-x+1;counts[q]+=1;bands+=t
 print('heights,cutoffs,bands,max required q counts (0,1,2,3)',len(g),n,bands,counts)
assert any(a[1:5]==[33017419,33017419,5,3] for a in data('exact'))
print('Root bands needing subdivision',len({a[0] for a in scan if a[4]>3}))
