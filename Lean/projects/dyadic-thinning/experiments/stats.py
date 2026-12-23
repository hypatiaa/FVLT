import csv
seen={}
for fn in ('more','half','near','direct'):
 for l in list(csv.reader(open(fn+'.csv')))[1:]:
  r=list(map(int,l))
  if fn in ('half','near'):
   if r[0]:continue
   r=r[1:]
  h,j,q,n=r[:4]
  key=(h,j)
  if key in seen:assert seen[key]==(q,n,r[8])
  seen[key]=(q,n,r[8])
print('Active heights, layer transitions',len(set(h for h,j in seen)),len(seen))
print('Adjacent failures',[(h,j,4*n-q) for (h,j),(q,n,z) in seen.items() if 4*n>q][:20])
print('Base failures',sum(z>0 for q,n,z in seen.values()))
print('Largest fraction needed, height, target layer',max((4**(j-3)*n/seen[h,4][0],h,j+1) for (h,j),(q,n,z) in seen.items()))
