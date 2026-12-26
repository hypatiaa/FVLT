import comparator as c,os,json,shutil,hashlib
from pathlib import Path
src=c.ROOT
d=Path('isolatedPack48').resolve()
d.mkdir(exist_ok=True)
c.ROOT=d
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
for name in ['Mod9Energy.lean','Mod9Energy.olean','CubicSupport.lean','CubicSupport.olean']:
 shutil.copyfile(src/name,d/name)
(d/'mathlib.path').write_text(os.environ['LEAN_PATH'])
(d/'runtime.json').write_text(json.dumps({p.name:sha(p) for p in d.iterdir() if p.is_file()}))
shutil.copy('packGate.prefix',d)
for p in ['Rewire48.lean','Rewire48.olean','FilteredPrefixInvolution.olean','Rematch47.olean','Exponent47.olean','Filter47.olean','Power46.olean','Dilation19Over13.olean','Dilation46.olean','Boundary45.olean','PrimePairSwap.olean']:
 shutil.copy(next(Path(f)/p for f in os.environ['LEAN_PATH'].split(':') if (Path(f)/p).exists()),d)
k='packGate'
spec=dict(prefix=sha(d/'packGate.prefix'),dependencies={p.name:sha(p) for p in d.glob('*.olean')},contract=dict(domain='squarefree coprime prefix and all single prime rewiring packings',quantifiers=[['forall','n','Nat']],normalization=dict(factor='1/1'),exponent=dict(twiceExponent='1'),hypotheses=['for every n a packing leaving at most sqrt n vertices'],independent=['RH','GRH','principalWindow'],goal='square root bounds for T and S 1'))
(d/'packGate.json').write_text(json.dumps(spec))
def run(op,**kw):return c.run(op,k,**kw)
a=run('show')
v=a['definition']
assert not run('fidelity',reading=v.replace('1/1','1/2'))['match']
h=run('fidelity',reading=v)
f=run('freeze',reading=v,fidelity_receipt=h['receipt'])
print(a['digest'],f['receipt'],flush=True)
b=run('check',digest=a['digest'],frozen_receipt=f['receipt'],proof='exact Rewire48.boundary pack h')
print(b['status'],b['proof_scope']['kernel_replayed'],b['diagnostic'][:350])
assert b['proof_scope']['kernel_replayed']

















