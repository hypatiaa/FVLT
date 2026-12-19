from pathlib import Path
import numpy as np
exec(Path('experiment.py').read_text().split('for control in range(4):')[0])
t=np.vstack([calc(x,0) for x in train])
r=np.loadtxt('rows.csv',delimiter=',',skiprows=1,dtype=np.int64)
for ix in [[2],[3],[2,3]]:
 w=np.linalg.lstsq(t[:,ix],t[:,4],rcond=None)[0]
 print(ix,w,'relative RMSE',np.linalg.norm(r[:,4]-r[:,ix]@w)/np.linalg.norm(r[:,4]))
for name,rows in [('test',r),('extra',np.vstack([calc(x,0) for x in [1000003,1414213,2000003,5000011,7500019,10000019]]))]:
 print(name)
 for x in np.unique(rows[:,0]):
  a=rows[rows[:,0]==x]
  print(x,*a[:,3:].sum(0),round(np.maximum(a[:,5],0).sum()/x,5),round((a[:,4]@a[:,4]-a[:,5]@a[:,5])/(a[:,4]@a[:,4]),4))
