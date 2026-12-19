"""Check saved outputs and calculate deterministic diagnostics."""
import csv,hashlib
from pathlib import Path
def read(name):
    with open(name) as f:return list(csv.DictReader(f))
p=read('predictions.csv')
o=read('observed.csv')
assert len(p)==len(o)==84
assert hashlib.sha256(Path('Latent.lean').read_bytes()).hexdigest() in Path('latent.log').read_text()
errors=[]
for r,s in zip(p,o):
    n,y=int(r['N']),int(r['Y'])
    assert (n,y)==(int(s['N']),int(s['Y'])) and y**3<=n<(y+1)**3
    assert 2*y*max(int(s['jump']),int(s['tailwidth']))<=n
    assert int(s['actual_net'])==int(r['predicted_net'])<0
    assert int(r['low_same'])-int(s['neg'])==int(r['low_opposite'])-int(s['pos'])==int(s['low_low'])//2
    errors.append(abs(2*(float(r['est_pos'])-float(r['est_neg']))/int(s['actual_net'])-1))
print('exact negative net',len(p),'individual count misses',sum(int(s['low_low'])>0 for s in o))
print('maximum relative error for density approximation',max(errors))
