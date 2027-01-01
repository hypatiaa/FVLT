import json
from itertools import product
data=json.load(open('live.json'))
assert data['box']['cube_complex_X_N']['f_vector']==[30,59,38,8]
entries={i['vertex']:i for i in data['links']}
rows=[]
for a,b,c in product(range(5),range(3),range(2)):
 v=entries[2**a*3**b*5**c]
 assert v['exponents']==[a,b,c]
 assert v['link_vertices']==1+(a>0)+(a<4)+(b>0)+(b<2)
 r=a+b+c;j=(b-c)%3
 assert (j+c)%3==b and r-(j+c)%3-c==a
 rows.append((r,j,v['link_vertices'],c))
counts=[len({x[:n] for x in rows}) for n in (2,3,4)]
assert counts==[20,26,30]
print('DivisorCAT0 PASS',counts,'also rank, J, c alone',len({(r,j,c) for r,j,v,c in rows}))
