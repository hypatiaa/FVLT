import comparator as c,os,json,shutil,hashlib
from pathlib import Path
src=c.ROOT
d=Path('isolatedTotal49').resolve()
d.mkdir(exist_ok=True)
c.ROOT=d
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
for name in ['Mod9Energy.lean','Mod9Energy.olean','CubicSupport.lean','CubicSupport.olean']:
 shutil.copyfile(src/name,d/name)
(d/'mathlib.path').write_text(os.environ['LEAN_PATH'])
(d/'runtime.json').write_text(json.dumps({p.name:sha(p) for p in d.iterdir() if p.is_file()}))
shutil.copy('totalGate.prefix',d)
for p in ['Total49.lean','Total49.olean','Progression49.olean','Rank49.olean','Balance49.olean','IsolatedCriterion49.olean','Bridge48.olean','MicaPacking48.olean','Isolated48.olean','Rewire48.olean','FilteredPrefixInvolution.olean','Rematch47.olean','Exponent47.olean','Filter47.olean','Power46.olean','Dilation19Over13.olean','Dilation46.olean','Boundary45.olean','PrimePairSwap.olean']:
 shutil.copy(next(Path(f)/p for f in os.environ['LEAN_PATH'].split(':') if (Path(f)/p).exists()),d)
k='totalGate'
spec=dict(prefix=sha(d/'totalGate.prefix'),dependencies={p.name:sha(p) for p in d.glob('*.olean')},contract=dict(domain='degree zero vertices including one in the eligible prefix',quantifiers=[['forall','n','Nat']],normalization=dict(factor='1/1'),exponent=dict(twiceExponent='1'),hypotheses=['finite rank and sign counts through eight billion','grouped prime counts modulo five above eight billion'],independent=['RH','GRH','principalWindow'],goal='isolatedCount n at most sqrt n'))
(d/'totalGate.json').write_text(json.dumps(spec))
def run(op,**kw):return c.run(op,k,**kw)
a=run('show')
v=a['definition']
assert not run('fidelity',reading=v.replace('1/1','1/2'))['match']
h=run('fidelity',reading=v)
f=run('freeze',reading=v,fidelity_receipt=h['receipt'])
print(a['digest'],f['receipt'],flush=True)
b=run('check',digest=a['digest'],frozen_receipt=f['receipt'],proof='exact Total49.uniformCost finite ap n')
print(b['status'],b['proof_scope']['kernel_replayed'],b['diagnostic'][:350])
assert b['proof_scope']['kernel_replayed']


















