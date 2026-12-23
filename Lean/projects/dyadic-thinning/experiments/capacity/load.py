import csv,collections
for file in ('large.csv','../direct.csv'):
 groups=collections.defaultdict(dict)
 for r in csv.DictReader(open(file)):
  h=int(r['h']);j=int(r['j'])
  g=groups[h];g[j]=int(r['Qj']);g[j+1]=int(r['Qnext'])
 for h,g in groups.items():
  loads=[4**(j-4)*q for j,q in g.items() if j>4]
  b=g[4]
  print(h,b,max(loads),sum(loads),max(loads)/b,sum(loads)/b,(sum(loads)+b-1)//b)
