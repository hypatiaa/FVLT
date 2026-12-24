from pathlib import Path
a={d:[s,b,w] for d,s,b,w in (map(int,l.split()) for l in open('300482.dat'))}
left=2731
with open('cross','w') as f:
 for d,(_,b,w) in reversed(a.items()):
  if not left:break
  if d%6!=1 or w!=1 or not b:continue
  for j,(s,_,k) in a.items():
   if 3*j>2*d+2 or not left or not b:break
   if j>10000 and j%6==5 and k==1 and s>=9:
    n=min(s-9,b,left)
    if not n:continue
    print(d,j,n,file=f)
    left-=n;b-=n;a[d][1]-=n;a[j][0]-=n
assert not left,left
with open('rem','w') as f:
 for d,(s,b,w) in a.items():print(d,s if s>=9 else 0,b,w,file=f)
p=Path('checktwo.cpp').read_text().replace('{"two"}','{"loop"}').replace('i%6==j%6','(i%6==j%6||(i%6==1&&j%6==5&&w[i]==1&&w[j]==1))').replace('assert(A[j]!=1);if(A[j]<9)','assert(A[j]>=9);if(i%6!=j%6)').replace('spent5==0','spent5==2731').replace('thin units','cross units')
Path('check.cpp').write_text(p)
