"""Nucleus only. Freeze the delayed estimate before evaluating signed row totals."""
import jepa, knot_phase as kp, json
xs=[4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304]
def split(v):
    n=len(v)//2
    if n==0:return 0
    return 2*sum(v[:n])**2+2*sum(v[n:])**2-sum(z*z for z in v)
def predict(x):
    a=[split(v) for _,v in kp.rows(x)]
    return max(0,sum(a)),sum(max(0,z) for z in a)
def curator(xs):
    return [max(0,sum(sum(v)**2-sum(z*z for z in v) for _,v in kp.rows(x))) for x in xs]
d,p=map(list,zip(*(predict(x) for x in xs)))
m=jepa.run('mask',target=curator(xs),visible='T=max(0,B0), x='+str(xs),baseline=p,metric='upper_bound')
t=m['trial']
jepa.run('predict',trial=t,values=d,method='sum raw split bounds then clip',assumptions='KnotPhase ordered rows, singleton contribution zero. Post-discovery deterministic grid, shared process.')
f=jepa.run('freeze',trial=t)
r=jepa.run('reveal',trial=t,commitment=f['receipt'])
assert all(a<=b<=c for a,b,c in zip(r['target'],d,p))
print(json.dumps(dict(x=xs,target=r['target'],delayed=d,phase=p,audit=jepa.run('audit',trial=t)),indent=2))
