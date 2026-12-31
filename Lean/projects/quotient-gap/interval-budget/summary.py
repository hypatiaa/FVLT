import csv,math
rows=[{k:float(v) if k!='metric' else v for k,v in row.items()} for row in csv.DictReader(open('maxima.csv')) if None not in row.values()]
for U in [1920,7680]:
 group=[x for x in rows if x['U']==U]
 for m in dict.fromkeys(x['metric'] for x in group):
  sub=[x for x in group if x['metric']==m]
  x=max(sub,key=lambda x:x['maximum'])
  print(U,m,len(sub),*['%.9g'%x[k] for k in ('maximum','lane','k','a','b','actual','cap','bestCost')],math.sqrt(x['maximum']))
