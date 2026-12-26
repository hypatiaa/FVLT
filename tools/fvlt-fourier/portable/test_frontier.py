import comparator as c,jepa as j,json,tempfile
from pathlib import Path
def run():
 assert len(c.run()['challenges'])==17
 for name in c.run()['challenges']: assert c.run('show',name)['target']
 for n in ['cubicCoordinates','cubicIngham']:
  def comp(op,**kw):return c.run(op,n,**kw)
  a=comp('show');v=a['definition'];print(n,a['digest'],flush=True)
  for bad in [v.replace('-1/2','1/2'),v.replace('"120"','"80"'),v.replace('forall','exists'),v.replace('"hypotheses":[','"hypotheses":["RH",')]:
   assert not comp('fidelity',reading=bad)['match']
  alt=v.replace('-1/2','-0.5').replace('forall','∀')
  t=j.run('mask',challenge=n,discovery=True,visible='regression',baseline=[0])['trial']
  j.run('predict',t,reading=alt,values=[1],assumptions='regression only',method='fixture')
  h=j.run('fidelity',t,reading=alt);assert h['match']
  j.run('freeze',t,reading=alt,fidelity_receipt=h['receipt'])
  assert j.run('audit',t)['chain_valid']
  r=comp('fidelity',reading=alt)
  f=comp('freeze',reading=alt,fidelity_receipt=r['receipt'])
  print('freeze pass',flush=True)
  k=comp('check',digest=a['digest'],frozen_receipt=f['receipt'],proof='exact fromComplex253 conv253 (wave253 r γ) limit' if n=='cubicCoordinates' else 'apply fromComplex253 conv253 (wave253 r γ)')
  print(k['status'],k['proof_scope']['kernel_replayed'],k['diagnostic'][:300],flush=True)
  assert k['proof_scope']['kernel_replayed']==(n=='cubicCoordinates') and (k['status']=='accepted')==(n=='cubicCoordinates')
 print('PASS')
with tempfile.TemporaryDirectory() as t:
 j.DB=Path(t)/'test.sqlite'
 run()
