from pathlib import Path
import numpy as np
s=Path('experiment.py').read_text().split('for control in range(4):')[0]
s=s.replace('if control:a=', 'if False:a=').replace('shared=np.zeros_like(e)','shared=np.zeros_like(e)\n labels=np.random.default_rng(control*10000000+x).permutation(e) if control else e').replace('u[:,e%k','u[:,labels%k').replace('np.gcd.outer(e,e)','np.gcd.outer(labels,labels)')
exec(s)
for control in range(4):
 t=np.vstack([calc(x,control) for x in train])
 r=np.vstack([calc(x,control) for x in test])
 # Score B0 row itself, held fixed for every graph
 assert np.array_equal(r[:,5],np.loadtxt('rows.csv',delimiter=',',skiprows=1,dtype=np.int64)[:,5])
 for ix in [[2],[2,3]]:
  w=np.linalg.lstsq(t[:,ix],t[:,5],rcond=None)[0]
  print('graph',control,'columns',ix,'coefficients',w,'row relative RMSE',np.linalg.norm(r[:,5]-r[:,ix]@w)/np.linalg.norm(r[:,5]))
