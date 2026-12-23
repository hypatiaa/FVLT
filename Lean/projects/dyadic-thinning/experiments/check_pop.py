from dyad_verify import check,heights,audit
import json
b=json.load(open('pop_audit.json'))
print('h,x,N4,N5,Q4,Q5,4Q5-Q4,price,H16,lastLayer,maxInteriorExcess')
for h in heights:print(*check(h),sep=',')
for v,t in zip(json.loads(b['visible']['visible'])['rows'],b['revealed']['target'],strict=True):
 r=check(v[0])
 assert [r[0],r[1],r[2],r[4]]==v and r[6]==t
 print(*r,sep=',')
